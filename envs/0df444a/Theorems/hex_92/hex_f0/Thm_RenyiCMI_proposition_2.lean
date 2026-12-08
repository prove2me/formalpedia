-- Prove2me | Theorems.hex_92.hex_f0.Thm_RenyiCMI_proposition_2
-- name    : RenyiCMI.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:22.282525+00:00
-- url     : https://prove2.me/theorems/92f0de63-303f-5213-9c52-c069256a5bd8
-- title:
--   Proposition 2: fifteen variational formulas (4.7)-(4.14) for $I(A;B|C)_\rho$, optima interchangeable and attained at the marginals
-- statement:
--   Let $\rho_{ABC}$ be a state and $F(\tau,\theta,\omega)=\Delta(\rho_{ABC},\tau_{AC},\theta_{BC},\omega_C)$. Then $I(A;B|C)_\rho$ equals each of the fifteen expressions
--   $\Delta(\rho,\rho_{AC},\rho_{BC},\rho_C)$, $\inf_\tau F(\tau,\rho_{BC},\rho_C)$, $\inf_\theta F(\rho_{AC},\theta,\rho_C)$, $\sup_\omega F(\rho_{AC},\rho_{BC},\omega)$, $\inf_\tau F(\tau,\rho_{BC},\tau_C)$, $\inf_\tau\sup_\omega F(\tau,\rho_{BC},\omega)$, $\inf_\theta F(\rho_{AC},\theta,\theta_C)$, $\inf_\theta\sup_\omega F(\rho_{AC},\theta,\omega)$, $\inf_\sigma F(\sigma_{AC},\sigma_{BC},\rho_C)$, $\inf_{\tau,\theta}F(\tau,\theta,\rho_C)$, $\inf_\sigma F(\sigma_{AC},\sigma_{BC},\sigma_C)$, $\inf_{\tau,\theta}F(\tau,\theta,\tau_C)$, $\inf_{\tau,\theta}F(\tau,\theta,\theta_C)$, $\inf_\sigma\sup_\omega F(\sigma_{AC},\sigma_{BC},\omega)$, $\inf_{\tau,\theta}\sup_\omega F(\tau,\theta,\omega)$ (4.7)-(4.14),
--   with optimizations over states obeying (4.3) and over $\sigma_{ABC}$ with $\operatorname{supp}\rho_{ABC}\subseteq\operatorname{supp}\sigma_{ABC}$. The infima and suprema can be interchanged (the four inf-sup expressions also equal $I(A;B|C)_\rho$ as sup-inf), and they are achieved by the marginals of $\rho_{ABC}$: the marginals are feasible and every expression equals $F$ at the marginals.
--
--   Differences from the source:
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: inf/sup over states obeying (4.3), resp. σ_ABC with supp ρ ⊆ supp σ_ABC, replaceable by min/max → EReal ⨅/⨆ over the subtypes FeasAC, FeasBC, FeasC, FeasABC, one constructor of Template per expression; reason: the same optimization sets; attainment is the separate clause (marginals feasible and every template equal to the value at the marginals)
--   - reading: "the infima and suprema can be interchanged" → for the four inf-sup expressions (4.9), (4.10), (4.13), (4.14) the sup-inf (templSwap) also equals I(A;B|C)_ρ; reason: interchange is meaningful only where an inf and a sup are nested
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Proposition 2, p. 9 (PDF 9)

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

/-- **Proposition 2** (arXiv:1403.6102v6, p. 9, Eqs. (4.7)-(4.14)). For every state `ρ_ABC`:
`I(A;B|C)_ρ` equals each of the fifteen expressions (4.7)-(4.14) (optimizations over states obeying
(4.3), resp. `σ_ABC` with `supp ρ ⊆ supp σ`); the infima and suprema can be interchanged; and they
are achieved by the marginals of `ρ_ABC` (the marginals are feasible and the objective at the
marginals equals each optimum). -/
theorem proposition_2 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    (∀ t : Template, templ t ρ (fun τ θ ω => ((delta ρ τ θ ω : ℝ) : EReal)) = ((cmi ρ : ℝ) : EReal)) ∧
    (∀ t : Template, templSwap t ρ (fun τ θ ω => ((delta ρ τ θ ω : ℝ) : EReal)) = ((cmi ρ : ℝ) : EReal)) ∧
    (WildeQIT.IsDensityOperator (margAC ρ) ∧ WildeQIT.IsDensityOperator (margBC ρ) ∧
      WildeQIT.IsDensityOperator (margC ρ) ∧ SuppCond ρ (margAC ρ) (margBC ρ) (margC ρ) ∧
      suppLE ρ ρ) ∧
    (∀ t : Template, templ t ρ (fun τ θ ω => ((delta ρ τ θ ω : ℝ) : EReal)) =
      ((delta ρ (margAC ρ) (margBC ρ) (margC ρ) : ℝ) : EReal)) := by sorry

end RenyiCMI
