-- Prove2me | Theorems.hex_50.hex_1e.Thm_originalIntrinsicCountEqualsSameStoppedModelRawCountV1
-- name    : originalIntrinsicCountEqualsSameStoppedModelRawCountV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:05:12.094775+00:00
-- url     : https://prove2.me/theorems/501e4f2b-17a1-5985-9b54-09c833969ed7
-- title:
--   The actual intrinsic ladder jump count agrees in mean with the equal-law model's raw count
-- statement:
--   For positive height bands, the termwise actual intrinsic jump count has the same lower integral as the raw jump count under any measurable stopped model with the same completed law and valid monotone envelopes.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Theorems.hex_a6.hex_bc.Thm_stoppedBivariatePositiveHeightCountsAdmitRawMeasurableTestV1
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Theorems.hex_94.hex_82.Thm_originalLadderJumpCountEqualsRawStoppedBivariateCountV1
import Theorems.hex_6b.hex_81.Thm_identicalStoppedBivariateLawsGiveIdenticalExpectedPositiveJumpCountsV1
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open Classical
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Classical

theorem originalIntrinsicCountEqualsSameStoppedModelRawCountV1
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (B : Γ → NNReal → WithTop NNReal × WithTop NNReal)
    (hB : AEMeasurable B Q)
    (h : NNReal) (At : Set NNReal) (Ah : Set ℝ)
    (ht : MeasurableSet At) (hh : MeasurableSet Ah) (hpos : ∀ v ∈ Ah, 0 < v)
    (hM : ∀ᵐ w ∂P.completion, (∀ t, 0 ≤ runningMaximum X t w) ∧
      Monotone (fun t => runningMaximum X t w)) :
    let D (w : NullMeasurableSpace Ω P) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let A (w : NullMeasurableSpace Ω P) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D w then
        (inverseLocalTime L s w, (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal)
      else (⊤,⊤)
    let V (p : NNReal → WithTop NNReal × WithTop NNReal) : Prop :=
      Monotone (fun s => (p s).1) ∧ Monotone (fun s => (p s).2) ∧
        (∀ s, (p s).1 = ⨅ r : NNReal, if s < r then (p r).1 else ⊤) ∧
        (∀ s, (p s).2 = ⨅ r : NNReal, if s < r then (p r).2 else ⊤)
    let rawCount (p : NNReal → WithTop NNReal × WithTop NNReal) :=
      let xl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).1 else ⊥
      let yl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).2 else ⊥
      ∑' s : NNReal, if 0 < s ∧ s ≤ h ∧ (p s).1 ≠ ⊤ ∧ (p s).2 ≠ ⊤ ∧
          xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧ (p s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
          ((p s).2.untopD 0 - (yl s).untopD 0:NNReal) ∈ (fun u : NNReal => (u:ℝ)) ⁻¹' Ah
        then (1:ENNReal) else 0
    let originalCount (w : Ω) :=
      ∑' s : NNReal, if 0 < s ∧ s ≤ h then
        let τ := inverseLocalTime L s w
        let τL := inverseLocalTimeLeft L s w
        if τ ≠ ⊤ ∧ τL ≠ ⊤ ∧
            τ.untopD 0 - τL.untopD 0 ∈ At ∧
            runningMaximum X (τ.untopD 0) w - sSup {a : ℝ | ∃ r : NNReal, r < s ∧
              (inverseLocalTime L r w) ≠ ⊤ ∧
              a = runningMaximum X ((inverseLocalTime L r w).untopD 0) w} ∈ Ah
          then (1:ENNReal) else 0
        else 0
    Measurable A → Measure.map A P.completion = Measure.map B Q →
    (∀ᵐ w ∂P.completion, V (A w)) → (∀ᵐ w ∂Q, V (B w)) →
    (∫⁻ w, originalCount w ∂P) = ∫⁻ w, rawCount (B w) ∂Q := by sorry
