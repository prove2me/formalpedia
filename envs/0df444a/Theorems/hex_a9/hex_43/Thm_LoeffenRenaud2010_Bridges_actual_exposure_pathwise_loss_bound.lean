-- Prove2me | Theorems.hex_a9.hex_43.Thm_LoeffenRenaud2010_Bridges_actual_exposure_pathwise_loss_bound
-- name    : LoeffenRenaud2010.Bridges.actual_exposure_pathwise_loss_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:28:50.506365+00:00
-- url     : https://prove2.me/theorems/a943d058-947a-50a5-a827-d9107840c33f
-- title:
--   The large mark exposure integral is bounded by the terminal loss
-- statement:
--   Every counted large mark forces original ruin at its own time and there can only be one such mark.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_exposure_pathwise_loss_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x q S K M : ℝ) (hq : 0 ≤ q) (hK : 0 < K) (hM : 0 ≤ M)
    (D : ℝ≥0 → Ω → ℝ) (hD : LoeffenRenaud2010.admissible X x D) (w : Ω) :
    let Z := fun p : ℝ≥0 × Ω => Function.leftLim (fun u => x+X.X u p.2-rightLimit D u p.2) p.1
    let E := {p : ℝ≥0 × Ω | 0 < p.1 ∧ p.1 ≤ 1 ∧ (p.1 : ℝ≥0∞) ≤ ruinTime X x D p.2 ∧ 0 ≤ Z p ∧ Z p ≤ M}
    let R := 2*(M+max (S/K) 0)+1
    let c := Real.exp (-q)*(K/2)
    let g := (Iic (-R)).indicator (fun y => ENNReal.ofReal (c*(-y)))
    let f := E.indicator (fun _ => (1 : ℝ≥0∞))
    let j := fun t => X.X t w-Function.leftLim (fun u => X.X u w) t
    let NX := (Measure.count.restrict {t | 0 < t ∧ j t ≠ 0}).map (fun t => (t,j t))
    (∫⁻ p in Iic (1 : ℝ≥0) ×ˢ (univ : Set ℝ), f (p.1,w)*g p.2 ∂NX) ≤
      ENNReal.ofReal (-LoeffenRenaud2010.discountedTerminal X q x S K D w) := by
  sorry
