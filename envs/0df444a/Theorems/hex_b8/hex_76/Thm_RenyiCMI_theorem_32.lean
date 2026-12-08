-- Prove2me | Theorems.hex_b8.hex_76.Thm_RenyiCMI_theorem_32
-- name    : RenyiCMI.theorem_32
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:54:39.165923+00:00
-- url     : https://prove2.me/theorems/b876a8b4-e84c-509f-87e4-b52de4f351d4
-- title:
--   Theorem 32 (corrected: for $\alpha>1$ needs $\operatorname{supp}\sigma^*$ inside the $\sigma$-marginal on both sides): duality $I_\alpha(A;B|C)_\psi=I_\alpha(B;A|D)_\psi$
-- statement:
--   For every pure four-party state $\psi_{ABCD}$ (a unit vector on $H_A\otimes H_B\otimes H_C\otimes H_D$) and every $\alpha\in(0,1)\cup(1,\infty)$ such that $\alpha<1$, or $\alpha>1$ and on each side the support of the (A.2) operator $Y_\alpha$ lies in the support of the marginal that carries the optimized $\sigma$ ($\operatorname{supp}Y_\alpha(\psi_{ABC})\subseteq\operatorname{supp}\psi_{BC}$ and $\operatorname{supp}Y_\alpha(\psi_{BAD})\subseteq\operatorname{supp}\psi_{AD}$),
--   $$I_\alpha(A;B|C)_\psi=I_\alpha(B;A|D)_\psi,\qquad(7.6)$$
--   both sides being Definition 7: on the left for $\psi_{ABC}$, on the right for $\psi_{ABD}$ with $B$ in the first slot, $A$ in the second and $D$ conditioning (infimum over $\sigma_{AD}$).
--
--   Differences from the source:
--   - correction: (7.6) for every pure ψ_ABCD and every α ∈ (0,1) ∪ (1,∞) → (7.6) when α < 1, or α > 1 and suppLE (sigmaStarCore ψ_ABC α) ψ_BC ∧ suppLE (sigmaStarCore ψ_BAD α) ψ_AD; reason: the proof uses Proposition 8 on both sides, which fails for α > 1 exactly when supp Y_α ⊄ supp of the σ-marginal; then that side is strictly below its closed form while the closed forms (7.7), (7.8) agree; counterexample: the marginal ψ_ABC of a random pure state on 2×3×3×2 (ψ_BC of rank 4 < 9, ψ_AD positive definite): at α = 1.2, 1.5, 2, 3 a feasible σ_BC supported on supp ψ_BC gives Δ_α(ψ_ABC, ψ_AC, ψ_C, σ_BC) below I_α(B;A|D)_ψ by up to 0.024, 0.085, 0.34, 0.90 (DISPROOF.md); when both sides fail (both σ-marginals rank-deficient) random states still give unequal sides (gaps up to 0.47); no failure for α < 1 — excluded cases: α > 1 with supp Y_α ⊄ supp ψ_BC or supp Y_α(ψ_BAD) ⊄ supp ψ_AD
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: pure state ψ_ABCD and I_α(B;A|D)_ψ → unit vector ψ : A × B × C × D → ℂ; renyiCMI (psiABC ψ) and renyiCMI (psiBAD ψ), ψ_ABD regrouped as B × A × D; reason: Definition 7 with B in the first slot and D conditioning; same quantities
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Theorem 32, p. 26 (PDF 26)

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_15.hex_c5.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.hex_3d.hex_33.Def_RenyiCMI_Basic
import Definitions.hex_dd.hex_4b.Def_RenyiCMI_Core
import Definitions.hex_9b.hex_f3.Def_RenyiCMI_Optimized

namespace RenyiCMI

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

/-- **Theorem 32** (arXiv:1403.6102v6, p. 26, Eq. (7.6)), corrected for `α > 1`. For a pure
four-party state `ψ_ABCD` and `α ∈ (0,1) ∪ (1,∞)`, `I_α(A;B|C)_ψ = I_α(B;A|D)_ψ` (Definition 7 on
both sides; on the right `B` is the first system, `A` the second and `D` the conditioning one, for
`ψ_ABD`), provided `α < 1`, or `α > 1` and on each side the support of the (A.2) operator
`Tr_A{ψ_C^{(α−1)/2} ψ_AC^{(1−α)/2} ψ_ABC^α ψ_AC^{(1−α)/2} ψ_C^{(α−1)/2}}` (resp. its `ABD`
analogue) lies in the support of `ψ_BC` (resp. `ψ_AD`), the premise under which Proposition 8, used
by the paper's proof, holds. -/
theorem theorem_32 {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (ψ : A × B × C × D → ℂ) (hψ : IsUnitVec ψ) (α : ℝ) (hα : α ∈ Set.Ioo 0 1 ∪ Set.Ioi 1)
    (hcorr : α < 1 ∨ (suppLE (sigmaStarCore (psiABC ψ) α) (margBC (psiABC ψ)) ∧
      suppLE (sigmaStarCore (psiBAD ψ) α) (margBC (psiBAD ψ)))) :
    renyiCMI (psiABC ψ) α = renyiCMI (psiBAD ψ) α := by sorry

end RenyiCMI
