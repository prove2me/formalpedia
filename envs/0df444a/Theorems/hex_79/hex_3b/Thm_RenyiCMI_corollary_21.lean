-- Prove2me | Theorems.hex_79.hex_3b.Thm_RenyiCMI_corollary_21
-- name    : RenyiCMI.corollary_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:47:17.059819+00:00
-- url     : https://prove2.me/theorems/793b577e-3198-5094-887b-04cd44ec0122
-- title:
--   Corollary 21: $\tilde\Delta_\alpha(\rho,\rho_{AC},\rho_C,\rho_{BC})\to I(A;B|C)_\rho$ as $\alpha\to1$, positive definite $\rho$
-- statement:
--   For every positive definite state $\rho_{ABC}$,
--   $$\lim_{\alpha\to1}\tilde\Delta_\alpha(\rho_{ABC},\rho_{AC},\rho_C,\rho_{BC})=I(A;B|C)_\rho\qquad(6.15)$$
--   (ordering (6.1), two-sided limit).
--
--   Differences from the source:
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: S(H)++ → Matrix.PosDef together with WildeQIT.IsDensityOperator; reason: the same set (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: Δ_α(ρ, X, Y, Z) / Δ̃_α(ρ, X, Y, Z), the variant fixed by the order of the last three arguments → deltaα o ρ τ ω θ α / deltaTα o ρ τ ω θ α with an explicit o : Ordering and fixed argument roles ρ, τ_AC, ω_C, θ_BC; reason: the paper identifies each variant by the operator ordering of its last three arguments (p. 14); same quantity
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
--   - encoding: lim_{α→1} → Tendsto … (𝓝[≠] 1) (𝓝 …) in EReal; reason: the paper's limit is two-sided with α ≠ 1; the limit value is real
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Corollary 21, p. 21 (PDF 21)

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

/-- **Corollary 21** (arXiv:1403.6102v6, p. 21, Eq. (6.15)). For positive definite `ρ_ABC`,
`Δ̃_α(ρ_ABC, ρ_AC, ρ_C, ρ_BC) → I(A;B|C)_ρ` as `α → 1` (two-sided). -/
theorem corollary_21 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (hpd : ρ.PosDef) :
    Tendsto (fun α => deltaTα .tau_omega_theta ρ (margAC ρ) (margC ρ) (margBC ρ) α) (𝓝[≠] 1)
      (𝓝 ((cmi ρ : ℝ) : EReal)) := by sorry

end RenyiCMI
