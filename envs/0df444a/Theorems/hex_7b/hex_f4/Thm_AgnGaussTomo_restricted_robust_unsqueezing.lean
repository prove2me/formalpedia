-- Prove2me | Theorems.hex_7b.hex_f4.Thm_AgnGaussTomo_restricted_robust_unsqueezing
-- name    : AgnGaussTomo.restricted_robust_unsqueezing
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-09T01:49:24.743429+00:00
-- url     : https://prove2.me/theorems/7bf47d3d-b174-57d5-ae2d-142fe95bc7ce
-- title:
--   Published robust unsqueezing copy bound on an explicit squeezing regime
-- statement:
--   For $n\ge1$, contamination tolerance $0<o\le 10^{-12}$ and failure probability $0<\delta<1/2$, assume $\log(1+5\,\mathrm{LL}(\kappa))\le n/o^2$. Gaussian measurements suffice to return a physical Gaussian state whose trace distance to the input is at most $60000no(1+|\log o|)$ with probability at least $1-\delta$, using at most $10^{25}n^3\mathrm{LL}(\kappa)\log^5(1/\delta)/o^2$ copies. The input need only lie within $o$ of some Gaussian whose inverse covariance norm is bounded by $\kappa$.
-- source:
--   A restricted version of Theorem 3.4 of Arulandu, Chen, Chen, Li and Ma, Finding Gaussian Structure in Bosonic States, arXiv:2610.06810. Combines iterative_gaussian_reconstruction with confidence and accuracy accounting; the auxiliary restriction is explicit.

import Mathlib
import Definitions.hex_37.hex_38.Def_OptGaussTomo_boseGauss
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_93.hex_6a.Def_AgnGaussTomo_Succeeds
import Definitions.hex_fa.hex_94.Def_AgnGaussTomo_IsGaussianPOVM
import Definitions.hex_8e.hex_cb.Def_AgnGaussTomo_LL
import Definitions.hex_a1.hex_37.Def_AgnGaussTomo_opNorm
open MeasureTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)
open scoped ENNReal

namespace AgnGaussTomo
theorem restricted_robust_unsqueezing (n : ℕ) (hn : 1≤n) (δ κ o : ℝ)
    (hδ : 0<δ) (hδ' : δ<1/2) (hκ : 1≤κ) (ho : 0<o) (hos : o≤1/10^12)
    (hregime : Real.log (1+5*LL κ) ≤ n/o^2) :
    ∃ (N : ℕ) (S : AdaptiveScheme n N ((Fin n ⊕ Fin n → ℝ) × ℝ))
      (est : (Fin N → (Fin n ⊕ Fin n → ℝ) × ℝ) → State (Occupation (Fin n))),
      (N:ℝ) ≤ (10^25:ℝ)*(n:ℝ)^3/o^2*LL κ*Real.log (1/δ)^5 ∧
      AgnGaussTomo.IsGaussianScheme S ∧ (∀ x, est x ∈ OptGaussTomo.boseGauss n) ∧
      ∀ (ρ π : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
        (V : OscillatorCovariance (Fin n)), GaussianAt π.coefficients m V → opNorm V⁻¹ ≤ κ →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal o →
        Succeeds S ρ.coefficients (fun x => traceDist ρ.coefficients (est x).coefficients ≤
          ENNReal.ofReal (60000*(n:ℝ)*(o*(1+|Real.log o|)))) δ := by sorry
end AgnGaussTomo
