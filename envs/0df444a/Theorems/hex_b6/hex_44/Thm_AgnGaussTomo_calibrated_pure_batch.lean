-- Prove2me | Theorems.hex_b6.hex_44.Thm_AgnGaussTomo_calibrated_pure_batch
-- name    : AgnGaussTomo.calibrated_pure_batch
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-09T01:34:50.752927+00:00
-- url     : https://prove2.me/theorems/b6441f94-5e12-5905-95ea-0d2075dd972b
-- title:
--   Robust pure Gaussian estimation after a calibrated measurement batch
-- statement:
--   Given a resolution $\eta$ and failure probability $\delta$, a batch of at most $32768(2n)^2\log(e+2n+1/\delta+1/\eta)/\eta^2$ independent readouts from one Gaussian measurement suffices for the following guarantee. If the input is within trace distance $o$ of a pure Gaussian reference with covariance $S$, the seed $W$ satisfies $W\preceq 2S$, and $4o+15\eta\le1/1800$, the estimator returns a pure Gaussian state within trace distance $1801o+6750\eta$ of the input on a measurable event of probability at least $1-\delta$. The estimator is independent of $o$.
-- source:
--   Arulandu, Chen, Chen, Li and Ma, Finding Gaussian Structure in Bosonic States, Theorem 3.6. Combines a total variation oracle inequality with calibrated pure Gaussian reconstruction.

import Mathlib
import Definitions.hex_37.hex_38.Def_OptGaussTomo_boseGauss
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist
import Definitions.hex_55.hex_1b.Def_BosonicResources_IsGaussianMeasurement
open MeasureTheory ProbabilityTheory Matrix BosonicResources BosonicLearn MarkovChainCLT
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal Matrix MatrixOrder

namespace AgnGaussTomo

theorem calibrated_pure_batch (n : ℕ) (hn : 1≤n)
    (δ η : ℝ) (hδ : 0<δ) (hδ1 : δ<1) (hη : 0<η) (hη1 : η≤1) :
    ∃ (B : ℕ)
      (est : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →
        (Fin B → EuclideanSpace ℝ (Fin n ⊕ Fin n)) → State (Occupation (Fin n))),
      (B:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+1/δ+1/η)/η^2 ∧
      (∀ W x, est W x ∈ OptGaussTomo.bosePure n) ∧
      ∀ (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
        (ρ π : State (Occupation (Fin n))) (m : Fin n ⊕ Fin n → ℝ)
        (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (o : ℝ),
        IsGaussianMeasurement P W → IsGaussianState π m S → IsPure π → ((2:ℝ) • S-W).PosSemidef →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal o → 0≤o → 4*o+15*η ≤ 1/1800 →
        ∃ E : Set (Fin B → EuclideanSpace ℝ (Fin n ⊕ Fin n)), MeasurableSet E ∧
          ENNReal.ofReal (1-δ) ≤ (Measure.pi fun _ : Fin B => P.law ρ.coefficients) E ∧
          ∀ x ∈ E, traceDist ρ.coefficients (est W x).coefficients ≤ ENNReal.ofReal (1801*o+6750*η) := by sorry

end AgnGaussTomo
