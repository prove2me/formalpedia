-- Prove2me | Theorems.hex_58.hex_24.Thm_RenyiCMI_lemma_1
-- name    : RenyiCMI.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:49.211346+00:00
-- url     : https://prove2.me/theorems/58246ea8-5746-5622-a362-9fd5294d6ea4
-- title:
--   Lemma 1: $\Delta=I(A;B|C)_\rho+D(\rho_{AC}\|\tau_{AC})+D(\rho_{BC}\|\theta_{BC})-D(\rho_C\|\omega_C)$ under (4.3)
-- statement:
--   Let $\rho_{ABC},\tau_{AC},\theta_{BC},\omega_C$ be states obeying the support condition (4.3). Then
--   $$\Delta(\rho_{ABC},\tau_{AC},\theta_{BC},\omega_C)=I(A;B|C)_\rho+D(\rho_{AC}\|\tau_{AC})+D(\rho_{BC}\|\theta_{BC})-D(\rho_C\|\omega_C).\qquad(4.6)$$
--
--   Differences from the source:
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: D(ρ‖σ) of (1.7), with the factor [Tr ρ]⁻¹ and +∞ off support → published MomentPolytopes.QuantumFunctionals.relEntropy (no normalization factor, +∞ off support, EReal); reason: equal on states (Tr ρ = 1), the only arguments used
--   - encoding: identity of real numbers (every D finite under (4.3)) → identity in EReal; reason: under (4.3) every relative entropy is finite, so EReal addition and subtraction are ordinary arithmetic
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Lemma 1, p. 8 (PDF 8)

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

/-- **Lemma 1** (arXiv:1403.6102v6, p. 8, Eq. (4.6)). Under the support condition (4.3),
`Δ(ρ, τ_AC, θ_BC, ω_C) = I(A;B|C)_ρ + D(ρ_AC‖τ_AC) + D(ρ_BC‖θ_BC) − D(ρ_C‖ω_C)`. -/
theorem lemma_1 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (τ : Matrix (A × C) (A × C) ℂ) (hτ : WildeQIT.IsDensityOperator τ)
    (θ : Matrix (B × C) (B × C) ℂ) (hθ : WildeQIT.IsDensityOperator θ)
    (ω : Matrix C C ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (hsupp : SuppCond ρ τ θ ω) :
    ((delta ρ τ θ ω : ℝ) : EReal) =
      ((cmi ρ : ℝ) : EReal) + MomentPolytopes.QuantumFunctionals.relEntropy (margAC ρ) τ +
        MomentPolytopes.QuantumFunctionals.relEntropy (margBC ρ) θ -
        MomentPolytopes.QuantumFunctionals.relEntropy (margC ρ) ω := by sorry

end RenyiCMI
