-- Prove2me | Theorems.hex_49.hex_68.Thm_RenyiCMI_corollary_16
-- name    : RenyiCMI.corollary_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:31.756023+00:00
-- url     : https://prove2.me/theorems/4968a0e0-2de9-59f3-9858-46400409e09c
-- title:
--   Corollary 16: $\Delta_\alpha(\rho,\rho_{AC},\rho_C,\rho_{BC})\ge0$, $I_\alpha(A;B|C)_\rho\ge0$ and (5.37) $\ge0$ for $\alpha\in[0,1)\cup(1,2]$
-- statement:
--   For every state $\rho_{ABC}$ and $\alpha\in[0,1)\cup(1,2]$:
--   $$\Delta_\alpha(\rho_{ABC},\rho_{AC},\rho_C,\rho_{BC})\ge0,\qquad I_\alpha(A;B|C)_\rho\ge0,\qquad\inf_{\theta_{BC}}\sup_{\omega_C}\Delta_\alpha(\rho_{ABC},\rho_{AC},\omega_C,\theta_{BC})\ge0\ (5.37).$$
--
--   Differences from the source:
--   - reading: "some Rényi generalizations … are non-negative … This includes Δ_α(ρ, ρ_AC, ρ_C, ρ_BC) and the one from Definition 7" → the named instances Δ_α(ρ, ρ_AC, ρ_C, ρ_BC), I_α(A;B|C)_ρ, and the worked example (5.37) of the proof; reason: "some" is specified only through the named instances
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: Δ_α(ρ, X, Y, Z) / Δ̃_α(ρ, X, Y, Z), the variant fixed by the order of the last three arguments → deltaα o ρ τ ω θ α / deltaTα o ρ τ ω θ α with an explicit o : Ordering and fixed argument roles ρ, τ_AC, ω_C, θ_BC; reason: the paper identifies each variant by the operator ordering of its last three arguments (p. 14); same quantity
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Corollary 16, p. 18 (PDF 18)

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

/-- **Corollary 16** (arXiv:1403.6102v6, p. 18). For every state `ρ_ABC` and `α ∈ [0,1) ∪ (1,2]`:
`Δ_α(ρ_ABC, ρ_AC, ρ_C, ρ_BC) ≥ 0`, `I_α(A;B|C)_ρ ≥ 0` (Definition 7), and the example (5.37)
`inf_θ sup_ω Δ_α(ρ_ABC, ρ_AC, ω_C, θ_BC) ≥ 0`. -/
theorem corollary_16 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (α : ℝ) (hα : α ∈ Set.Ico 0 1 ∪ Set.Ioc 1 2) :
    0 ≤ deltaα .tau_omega_theta ρ (margAC ρ) (margC ρ) (margBC ρ) α ∧ 0 ≤ renyiCMI ρ α ∧
      0 ≤ derivedRenyi .tau_omega_theta .infThetaSupOmega ρ α := by sorry

end RenyiCMI
