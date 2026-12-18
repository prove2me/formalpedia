-- Prove2me | Theorems.hex_98.hex_07.Thm_CliffStabSim_Update_proxy_commutation
-- name    : CliffStabSim.Update.proxy_commutation
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:35.458481+00:00
-- url     : https://prove2.me/theorems/98078f52-d115-5cc5-af0f-298b12f018a8
-- title:
--   Sec. VII B, Eq. (159) — effective commutation on the frame state equals proxy commutation
-- statement:
--   Let $G_1,\dots,G_n$ be an admissible set (Definition 2) uniquely stabilizing the normalized state $\psi_0$, and $\hat P_{G_1},\dots,\hat P_{G_n}$ a valid set of Pauli proxies. Consider any point of the frame-state execution of the measurement-conjugated picture, with frame state $\psi^{\mathrm{fr}}$, accumulated error $E$ and current frame generators $G'^{\mathrm{fr}}=c\,\tilde G_1\cdots\tilde G_s$. For an effectively measured operator $M$ of a generator $G_j$, write $\tilde M=E^\dagger ME=D_MG_j$ and $\hat P_{\tilde M}=D_M\hat P_{G_j}$. Then for every current frame generator there is $\lambda\in\{\pm1\}$ with
--   $$[\tilde M,G'^{\mathrm{fr}}]\,\psi^{\mathrm{fr}}=\lambda\,\psi^{\mathrm{fr}},\qquad[\hat P_{\tilde M},\hat P_{G'^{\mathrm{fr}}}]=\lambda I\qquad\text{(Eq. (159))}.$$
--
--   Differences from the source:
--   - encoding: 'any current generator G'^fr of the frame state' (a product of Pauli-dressed original generators) → frame words reachable in the inductive frame-state execution `FrameReach` (pivot rule on words; errors accumulated into E); reason: the measurement-conjugated update of Sec. VII A written as a transition relation
--   - reading: Pauli-or-hook errors (single-qubit Pauli errors and Clifford errors each equal to a Clifford factor with the same support, p. 14) → a data-error step is `X_q^a Z_q^b` or an element of `L_C`; reason: hook errors are the Clifford factors themselves (p. 14); products of several errors are sequences of steps
--   - reading: M̃ = E† M E = D_M M with M the original generator; P̂_M̃ = D_M P̂_M → M an effectively measured operator of G_j (Eq. (127)), D_M := E† M E G_j†, proxy version D_M P̂_{G_j}; reason: the definition on p. 24 with the measured operator of Eq. (127) in place of the noiseless generator, as in Algorithm 1 step 1
--   - reading: valid Pauli proxies → IsValidProxySet, which includes Hermitian proxies; reason: the proxies are the stabilizer generators of the Pauli-stabilizer state of Algorithm 1
-- source:
--   Takada, Bartlett, Williamson, Exact efficient simulation of noisy logical magic states using Clifford stabilizers, arXiv:2609.16929v1, Sec. VII B, Eqs. (159)-(161), p. 24; Sec. VII A, Eqs. (148)-(151), p. 22

import Mathlib
import Definitions.hex_9a.hex_ab.Def_CliffStabSim_Update_Proxy

open Matrix

namespace CliffStabSim.Update

/-- Sec. VII B, Eq. (159) (arXiv:2609.16929v1, p. 24): with valid Pauli proxies, at every point of
the frame-state execution, the effective commutation sign `λ ∈ {±1}` between an effectively
measured operator `M̃ = E† M E` and any current frame generator `G'^fr` on the frame state
equals the commutation sign of their Pauli-proxy versions: `[M̃, G'^fr] ψ^fr = λ ψ^fr` and
`[P̂_{M̃}, P̂_{G'^fr}] = λ I`. -/
theorem proxy_commutation {n : ℕ} (F : FactoredGens n) (Q : Fin n → ZMod 2 × ZMod 2)
    (ψ₀ : Vec n) (hA : Admissible F Q) (hψ₀ : IsUnitVec ψ₀) (hst : ∀ j, F.gen j *ᵥ ψ₀ = ψ₀)
    (P : Fin n → Op n) (hP : IsValidProxySet F P)
    {ψ : Vec n} {W : Fin n → FrameWord n} {E : Op n} (hR : FrameReach F ψ₀ ψ W E)
    (j : Fin n) (M : Op n) (hM : M ∈ effMeasuredOf F j) (hMh : Mᴴ = M) :
    ∀ k : Fin n, ∃ μ : ℂ, (μ = 1 ∨ μ = -1) ∧
      gcomm (Eᴴ * M * E) ((W k).op F) *ᵥ ψ = μ • ψ ∧
      gcomm (proxyOp F P E M j) ((W k).proxy P) = μ • (1 : Op n) := by sorry

end CliffStabSim.Update
