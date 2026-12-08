-- Prove2me | Theorems.hex_89.hex_dd.Thm_RenyiCMI_corollary_37
-- name    : RenyiCMI.corollary_37
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:54.958715+00:00
-- url     : https://prove2.me/theorems/89dd2075-5219-5827-8cb2-1c62498e6c82
-- title:
--   Corollary 37 (corrected: for $\alpha>1$ needs $\operatorname{supp}\sigma^*\subseteq\operatorname{supp}\rho_{BC}$; attainment needs $\sigma^*$ feasible): closed form (A.13), unique minimizer
-- statement:
--   Let $\rho_{ABC}$ be a state and $\alpha\in(0,1)\cup(1,\infty)$, and suppose $\alpha<1$, or $\alpha>1$ and $\operatorname{supp}Y_\alpha\subseteq\operatorname{supp}\rho_{BC}$ for $Y_\alpha=\operatorname{Tr}_A\{\rho_C^{\frac{\alpha-1}2}\rho_{AC}^{\frac{1-\alpha}2}\rho_{ABC}^\alpha\rho_{AC}^{\frac{1-\alpha}2}\rho_C^{\frac{\alpha-1}2}\}$. (a) Then
--   $$I_\alpha(A;B|C)_\rho=\tfrac{\alpha}{\alpha-1}\log\operatorname{Tr}\big(\rho_C^{\frac{\alpha-1}2}\operatorname{Tr}_A\{\rho_{AC}^{\frac{1-\alpha}2}\rho_{ABC}^\alpha\rho_{AC}^{\frac{1-\alpha}2}\}\rho_C^{\frac{\alpha-1}2}\big)^{1/\alpha}.\qquad(A.13)$$
--   (b) If moreover $\sigma^*_{BC}=Y_\alpha^{1/\alpha}/\operatorname{Tr}Y_\alpha^{1/\alpha}$ of (A.2) is feasible for Definition 7 ($\operatorname{supp}\rho_{ABC}\subseteq\operatorname{supp}(I_A\otimes\sigma^*_{BC})$), then $\sigma^*_{BC}$ is a state, attains the infimum in Definition 7, and is the only feasible state that does. Both premises hold when $\rho_{ABC}$ is positive definite.
--
--   Differences from the source:
--   - correction: (A.13) for every state; infimum attained uniquely at σ*_BC for every state → (a) (A.13) when α < 1, or α > 1 and supp σ*_BC ⊆ supp ρ_BC (suppLE (sigmaStarCore ρ α) (margBC ρ)); (b) under the same premise and feasibility of σ*_BC, σ*_BC attains the infimum and is the unique feasible minimizer; reason: (a) as for Proposition 8: for α > 1 the formula fails exactly when supp Y_α ⊄ supp ρ_BC (counterexample in DISPROOF.md); (b) by Lemma 36, Δ_α(σ) = Δ_α(σ*) + D_α(σ*‖σ) on feasible σ, so the infimum is attained iff σ* is feasible, and σ* is infeasible for some rank-deficient states (audit/numerics/check_cor37_feasibility.py, about 14% of random rank-deficient 2×2×2 states) — excluded cases: (a) α > 1 with supp σ* ⊄ supp ρ_BC; (b) additionally σ* infeasible
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Corollary 37, p. 36 (PDF 36)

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

/-- **Corollary 37** (arXiv:1403.6102v6, p. 36, Eq. (A.13)), corrected. For `α ∈ (0,1) ∪ (1,∞)`:
(a) if `α < 1`, or `α > 1` and `supp σ*_BC ⊆ supp ρ_BC`, `I_α(A;B|C)_ρ` equals the closed form
(A.13);
(b) if moreover `σ*_BC` of (A.2) is feasible for Definition 7 (`supp ρ_ABC ⊆ supp(I_A ⊗ σ*_BC)`),
then `σ*_BC` is a state, attains the infimum in Definition 7, and is the unique feasible minimizer.
(Both premises hold when `ρ_ABC` is positive definite.) -/
theorem corollary_37 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (α : ℝ) (hα : α ∈ Set.Ioo 0 1 ∪ Set.Ioi 1)
    (hcorr : α < 1 ∨ suppLE (sigmaStarCore ρ α) (margBC ρ)) :
    renyiCMI ρ α = closedForm ρ α ∧
    (suppLE ρ (onBC A (sigmaStar ρ α)) →
      WildeQIT.IsDensityOperator (sigmaStar ρ α) ∧
      deltaα .tau_omega_theta ρ (margAC ρ) (margC ρ) (sigmaStar ρ α) α = renyiCMI ρ α ∧
      ∀ σ : FeasBC ρ, deltaα .tau_omega_theta ρ (margAC ρ) (margC ρ) σ.1 α = renyiCMI ρ α →
        σ.1 = sigmaStar ρ α) := by sorry

end RenyiCMI
