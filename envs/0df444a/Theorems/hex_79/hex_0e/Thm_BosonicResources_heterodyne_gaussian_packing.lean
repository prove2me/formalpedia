-- Prove2me | Theorems.hex_79.hex_0e.Thm_BosonicResources_heterodyne_gaussian_packing
-- name    : BosonicResources.heterodyne_gaussian_packing
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T17:45:57.759815+00:00
-- url     : https://prove2.me/theorems/790e38ab-78ee-584e-9561-da926d494966
-- title:
--   A squeezed Gaussian packing with small one-sample heterodyne relative entropy
-- statement:
--   For all sufficiently large $n$, $0<\varepsilon<0.005$ and $E>1$, there are $M\ge8$ centered Gaussian states with $\log M\ge A n^2$ and covariances bounded above by $EI$, for a universal $A>0$. Distinct states are farther than $2\varepsilon$ apart in trace distance. Their single heterodyne observations have laws $P_i=\mathcal N(0,\Sigma_i+I/2)$ satisfying $\mathrm{KL}(P_i\Vert P_j)\le B\varepsilon^2/(E^2 n)$ for universal $B>0$. Eq. (S107) uses $\lambda=2E$. A perturbation of $200\varepsilon<1$ gives strict separation by Eq. (S109), and the constant $B$ absorbs this rescaling in Eq. (S111).
-- source:
--   Chen et al., What resources are needed for optimal learning of bosonic Gaussian states?, Appendix C.3, proof of Theorem S7, Eqs. (S107)–(S111), with the packing of Lemma C.1. https://arxiv.org/html/2603.18136v2#A3.SS3

import Mathlib
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist

open MeasureTheory ProbabilityTheory InformationTheory BosonicLearn
open scoped ENNReal Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace BosonicResources

/-- The squeezed packing from arXiv:2603.18136v2, Appendix C.3, Eqs. (S107)–(S111).
Its states have disjoint trace-distance balls at the target accuracy. Vacuum noise
makes the one-observation relative entropy of each ordered pair small. -/
theorem heterodyne_gaussian_packing :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ ε : ℝ, 0 < ε → ε < 0.005 → ∀ E : ℝ, 1 < E →
      ∃ (M : ℕ) (ρ : Fin M → State (Occupation (Fin n)))
        (S : Fin M → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
        8 ≤ M ∧ A * (n : ℝ) ^ 2 ≤ Real.log M ∧
        (∀ a, IsGaussianState (ρ a) 0 (S a) ∧
          (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S a).PosSemidef) ∧
        (∀ a b, a ≠ b → ENNReal.ofReal (2 * ε) <
          traceDist (ρ a).coefficients (ρ b).coefficients) ∧
        ∀ a b, klDiv
          (multivariateGaussian 0 (S a + (1 / 2 : ℝ) • 1))
          (multivariateGaussian 0 (S b + (1 / 2 : ℝ) • 1)) ≤
          ENNReal.ofReal (B * ε ^ 2 / (E ^ 2 * n)) := by sorry

end BosonicResources
