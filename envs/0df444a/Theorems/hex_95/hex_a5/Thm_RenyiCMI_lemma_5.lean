-- Prove2me | Theorems.hex_95.hex_a5.Thm_RenyiCMI_lemma_5
-- name    : RenyiCMI.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:18.036217+00:00
-- url     : https://prove2.me/theorems/95a5d471-6127-5fd4-81cd-b14a52a9b8f8
-- title:
--   Lemma 5: $\Delta$ is monotone under local channels on $A$ and $B$ (4.29)
-- statement:
--   Let $\rho_{ABC},\tau_{AC},\theta_{BC},\omega_C$ be states obeying (4.3), and $\mathcal N_{A\to A'}$, $\mathcal M_{B\to B'}$ CPTP maps. Then
--   $$\Delta(\rho_{ABC},\tau_{AC},\theta_{BC},\omega_C)\ge\Delta((\mathcal N\otimes\mathcal M)(\rho_{ABC}),\mathcal N(\tau_{AC}),\mathcal M(\theta_{BC}),\omega_C).\qquad(4.29)$$
--
--   Differences from the source:
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: quantum operations N_{A→A′}, M_{B→B′} (CPTP maps, p. 6) → ℂ-linear maps with the published MomentPolytopes.QuantumFunctionals.IsCPTP, acting as N ⊗ id (chanFirst) or id_A ⊗ M ⊗ id_C (chanMid); A′, B′ arbitrary finite types; reason: the standard definition of a channel; same maps
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Lemma 5, p. 11 (PDF 11)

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

/-- **Lemma 5** (arXiv:1403.6102v6, p. 11, Eq. (4.29)). Under (4.3), for CPTP maps
`N : A → A'`, `M : B → B'`,
`Δ(ρ, τ, θ, ω) ≥ Δ((N ⊗ M)(ρ), N(τ_AC), M(θ_BC), ω_C)`. -/
theorem lemma_5 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (τ : Matrix (A × C) (A × C) ℂ) (hτ : WildeQIT.IsDensityOperator τ)
    (θ : Matrix (B × C) (B × C) ℂ) (hθ : WildeQIT.IsDensityOperator θ)
    (ω : Matrix C C ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (hsupp : SuppCond ρ τ θ ω)
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix A' A' ℂ) (hN : MomentPolytopes.QuantumFunctionals.IsCPTP N)
    (M : Matrix B B ℂ →ₗ[ℂ] Matrix B' B' ℂ) (hM : MomentPolytopes.QuantumFunctionals.IsCPTP M) :
    delta (chanFirst N (chanMid M ρ)) (chanFirst N τ) (chanFirst M θ) ω ≤
      delta ρ τ θ ω := by sorry

end RenyiCMI
