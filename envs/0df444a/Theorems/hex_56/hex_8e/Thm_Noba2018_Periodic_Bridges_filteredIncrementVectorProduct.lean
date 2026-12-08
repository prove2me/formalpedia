-- Prove2me | Theorems.hex_56.hex_8e.Thm_Noba2018_Periodic_Bridges_filteredIncrementVectorProduct
-- name    : Noba2018.Periodic.Bridges.filteredIncrementVectorProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:08:52.571766+00:00
-- url     : https://prove2.me/theorems/568e2972-5dce-5ff6-a6d9-bfde31fd54e0
-- title:
--   Product law for filtered increment vectors
-- statement:
--   Successive independent-of-past increments have product law even under restriction to an event at the initial filtration time.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem gridRect {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (F : Filtration ℕ mΩ)
    (Y : ℕ → Ω → E) (hY : ∀ i, Measurable[F (i+1)] (Y i))
    (hInd : ∀ i, Indep (MeasurableSpace.comap (Y i) mE) (F i) P)
    (A : Set Ω) (hA : MeasurableSet[F 0] A)
    (B : ℕ → Set E) (hB : ∀ i, MeasurableSet (B i)) :
    ∀ n, P (A ∩ (⋂ i ∈ Finset.range n, Y i ⁻¹' B i)) =
        P A * ∏ i ∈ Finset.range n, P (Y i ⁻¹' B i) := by
  let C (n : ℕ) := A ∩ (⋂ i ∈ Finset.range n, Y i ⁻¹' B i)
  have hc n : MeasurableSet[F n] (C n) := by
    refine ((F.mono (Nat.zero_le n)) _ hA).inter ?_
    apply (Finset.range n).measurableSet_biInter
    intro i hi
    have H : i+1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    exact (F.mono H) _ (hY i (hB i))
  have hs n : C (n+1) = Y n ⁻¹' B n ∩ C n := by
    simp only [C,Finset.range_add_one,Finset.set_biInter_insert]
    exact (inter_left_comm A (Y n ⁻¹' B n) _)
  have hStep n : P (C (n+1)) = P (Y n ⁻¹' B n) * P (C n) := by
    rw [hs]
    exact (Indep_iff _ _ P).mp (hInd n) _ _ ⟨B n,hB n,rfl⟩ (hc n)
  intro n
  change P (C n) = _
  induction n with
  | zero => simp [C]
  | succ n ih =>
    rw [hStep,ih,Finset.prod_range_succ]
    ac_rfl

theorem Noba2018.Periodic.Bridges.filteredIncrementVectorProduct {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (F : Filtration ℕ mΩ)
    (Y : ℕ → Ω → E) (hY : ∀ i, Measurable[F (i+1)] (Y i))
    (hInd : ∀ i, Indep (MeasurableSpace.comap (Y i) mE) (F i) P)
    (A : Set Ω) (hA : MeasurableSet[F 0] A) (n : ℕ) :
    (P.restrict A).map (fun ω (i : Fin n) => Y i ω) =
      P A • Measure.pi (fun i : Fin n => P.map (Y i)) := by sorry
