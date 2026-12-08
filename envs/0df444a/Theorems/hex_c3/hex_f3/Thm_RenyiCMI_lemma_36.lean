-- Prove2me | Theorems.hex_c3.hex_f3.Thm_RenyiCMI_lemma_36
-- name    : RenyiCMI.lemma_36
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:30.420926+00:00
-- url     : https://prove2.me/theorems/c3f3ef3c-21c8-5d7f-b58f-027a0f0f8606
-- title:
--   Lemma 36 (corrected: for $\alpha>1$ assumes $\operatorname{supp}\sigma^*_{BC}\subseteq\operatorname{supp}\sigma_{BC}$): quantum Sibson identity (A.1)
-- statement:
--   Let $\rho_{ABC}$, $\sigma_{BC}$ be states with $\operatorname{supp}\rho_{ABC}\subseteq\operatorname{supp}\sigma_{BC}$, $\alpha\in(0,1)\cup(1,\infty)$, and, if $\alpha>1$, $\operatorname{supp}\sigma^*_{BC}\subseteq\operatorname{supp}\sigma_{BC}$. Then
--   $$\Delta_\alpha(\rho_{ABC},\rho_{AC},\rho_C,\sigma_{BC})=\Delta_\alpha(\rho_{ABC},\rho_{AC},\rho_C,\sigma^*_{BC})+D_\alpha(\sigma^*_{BC}\|\sigma_{BC}),\qquad(A.1)$$
--   where $\sigma^*_{BC}=\big(\operatorname{Tr}_A\{\rho_C^{\frac{\alpha-1}2}\rho_{AC}^{\frac{1-\alpha}2}\rho_{ABC}^\alpha\rho_{AC}^{\frac{1-\alpha}2}\rho_C^{\frac{\alpha-1}2}\}\big)^{1/\alpha}$ normalized to unit trace (A.2).
--
--   Differences from the source:
--   - correction: (A.1) for every α ∈ (0,1) ∪ (1,∞) whenever supp ρ_ABC ⊆ supp σ_BC → (A.1) with the extra premise "α < 1 or supp σ*_BC of (A.2) ⊆ supp σ_BC"; reason: for α > 1, D_α(σ*‖σ) = +∞ by (1.8) when supp σ* ⊄ supp σ while the left side is finite; random 2×2×2 instances with rank-deficient σ_BC show this often (audit/numerics/check_sibson_lemma36.py); the algebra (A.4)-(A.12) holds when σ* is supported in σ, and for α < 1 the identity holds as printed — excluded cases: α > 1 with supp σ* ⊄ supp σ_BC
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
--   - encoding: D_α of (1.8) → petzRenyi (EReal, +∞ off support, ρ ̸⊥ σ as ρσ ≠ 0); reason: same definition
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Lemma 36, p. 35 (PDF 35)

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

/-- **Lemma 36** (arXiv:1403.6102v6, p. 35, Eq. (A.1)), corrected for `α > 1`. If
`supp ρ_ABC ⊆ supp σ_BC` and `α ∈ (0,1) ∪ (1,∞)`, and in case `α > 1` also
`supp σ*_BC ⊆ supp σ_BC`, then
`Δ_α(ρ, ρ_AC, ρ_C, σ_BC) = Δ_α(ρ, ρ_AC, ρ_C, σ*_BC) + D_α(σ*_BC‖σ_BC)` with `σ*` of (A.2). -/
theorem lemma_36 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (σ : Matrix (B × C) (B × C) ℂ) (hσ : WildeQIT.IsDensityOperator σ)
    (hsupp : suppLE ρ (onBC A σ)) (α : ℝ) (hα : α ∈ Set.Ioo 0 1 ∪ Set.Ioi 1)
    (hcorr : α < 1 ∨ suppLE (sigmaStar ρ α) σ) :
    deltaα .tau_omega_theta ρ (margAC ρ) (margC ρ) σ α =
      deltaα .tau_omega_theta ρ (margAC ρ) (margC ρ) (sigmaStar ρ α) α +
        petzRenyi α (sigmaStar ρ α) σ := by sorry

end RenyiCMI
