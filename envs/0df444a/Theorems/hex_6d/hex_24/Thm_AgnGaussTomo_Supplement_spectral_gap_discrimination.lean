-- Prove2me | Theorems.hex_6d.hex_24.Thm_AgnGaussTomo_Supplement_spectral_gap_discrimination
-- name    : AgnGaussTomo.Supplement.spectral_gap_discrimination
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-09T02:03:17.978302+00:00
-- url     : https://prove2.me/theorems/6d245bc1-5d0a-58ea-98da-c5fab5ba9dd9
-- title:
--   A spectral gap separates the outcome laws of pure-state estimators
-- statement:
--   Let two bosonic density operators $T_+,T_-$ act on any finite number of modes, with arbitrary outcome laws $P,Q$ on the same measurable space. Suppose the same pure-state estimator has infidelity at most $a$ on a measurable event of $P$-probability at least $2/3$, and at most $b$ on a measurable event of $Q$-probability at least $2/3$. If $\|T_++T_-\|_{\rm op}<2-a-b$, then $d_{\rm TV}(P,Q)\ge1/3$. The statement also covers nonmeasurable estimators and different accuracy guarantees.
-- source:
--   Alvan Arulandu, Sitan Chen, Ziyun Chen, Jerry Li and Eric Ma, Finding Gaussian Structure in Bosonic States, arXiv:2610.06810, Section 5.2, proof of Theorem 5.6 following Lemma 5.9. This independent reduction allows unequal infidelity thresholds.

import Mathlib
import Definitions.hex_91.hex_d0.Def_AgnGaussTomo_infid
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist

open QAlgorithms.Papers.Independent.Dependency50.P33 (State PureState rankOne)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.RealRegisters (Hilbert)
open MeasureTheory MarkovChainCLT
open scoped ENNReal

namespace AgnGaussTomo.Supplement
noncomputable section
/-- A spectral gap for the average input forces distinguishable output laws,
even for an arbitrary pure-state estimator without a measurability assumption.
The two tolerances can differ. -/
theorem spectral_gap_discrimination {n : ℕ} (ρp ρm : State (Occupation (Fin n)))
    (Tp Tm : Hilbert (Occupation (Fin n)) →L[ℂ] Hilbert (Occupation (Fin n)))
    (hTp : ∀ (v : Hilbert (Occupation (Fin n))) i,
      HasSum (fun j => ρp.coefficients i j * v j) ((Tp v) i))
    (hTm : ∀ (v : Hilbert (Occupation (Fin n))) i,
      HasSum (fun j => ρm.coefficients i j * v j) ((Tm v) i))
    {O : Type*} [MeasurableSpace O] (est : O → PureState (Occupation (Fin n)))
    (P Q : Measure O) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (a b : ℝ) (hgap : ‖Tp + Tm‖ < 2-a-b)
    (hp : ∃ B : Set O, MeasurableSet B ∧
      (∀ x ∈ B, infid ρp.coefficients (est x).1.coefficients ≤ a) ∧
      ENNReal.ofReal (2/3) ≤ P B)
    (hm : ∃ B : Set O, MeasurableSet B ∧
      (∀ x ∈ B, infid ρm.coefficients (est x).1.coefficients ≤ b) ∧
      ENNReal.ofReal (2/3) ≤ Q B) : 1/3 ≤ tvDist P Q := by sorry

end
end AgnGaussTomo.Supplement
