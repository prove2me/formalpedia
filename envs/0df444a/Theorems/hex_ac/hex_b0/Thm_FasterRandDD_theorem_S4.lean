-- Prove2me | Theorems.hex_ac.hex_b0.Thm_FasterRandDD_theorem_S4
-- name    : FasterRandDD.theorem_S4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:21.702405+00:00
-- url     : https://prove2.me/theorems/acb0b77d-5e08-5656-97a0-076aadbf884c
-- title:
--   Theorem S4 (corrected: CDD_K frames g_ℓ = g_{ℓ_{K−1}}⋯g_{ℓ_0}) — CDD_K bound, Eq. (11)
-- statement:
--   Let the system be $n$ qubits and the bath finite-dimensional, $H_{SB}=\sum_j(X_j\otimes B_{X,j}+Y_j\otimes B_{Y,j}+Z_j\otimes B_{Z,j})$ with Hermitian $B$'s, $J=\sum_j(\|B_{X,j}\|+\|B_{Y,j}\|+\|B_{Z,j}\|)$, $H_0$ Hermitian and commuting with $X^{\otimes n},Y^{\otimes n},Z^{\otimes n}$, $\beta=\|H_0\|$, $K\ge1$, $\tau\ge0$, $T=4^K\tau$. Let $D$ be the CDD$_K$ propagator (Eq. (6) with $L=4^K$ and frames $g_\ell=g_{\ell_{K-1}}\cdots g_{\ell_0}$, $(g_0,\dots,g_3)=(I,X,Y,Z)^{\otimes n}$) and $U_0=e^{-iH_0T}$. Then
--   $$\|D-U_0\|\le T(2\beta)^KJ\,2^{K(K-1)+1}\tau^K+\big[2JT+JT^2(2\beta+J)\big]J\tau\quad\big(=O(J\beta^K\tau^{K+1})+O(J^2\tau^2)\big).$$
--
--   Differences from the source:
--   - correction: (S70) g_ℓ = g_{ℓ_{K−1}}⋯g_{ℓ_1}g_{ℓ_0}g_{ℓ_1}†⋯g_{ℓ_{K−1}}† → g_ℓ = g_{ℓ_{K−1}}⋯g_{ℓ_1}g_{ℓ_0}; reason: the proof's (S72) with f_α = ∏_k α_{ℓ_k} (S76)-(S78) holds for the digit product; the printed (S70) gives g_ℓ H_SB g_ℓ† with sign x_{ℓ_0} only (the higher digits cancel), i.e. periodic XY4, which is not the concatenated sequence of [26] the theorem is about; no case is excluded
--   - generalization: one system qubit (SM; with the remark 'n is divisible by 4 so that G forms a group') → n system qubits, H_SB = Σ_j (X_j⊗B_{X,j} + Y_j⊗B_{Y,j} + Z_j⊗B_{Z,j}), J = Σ_j (‖B_{X,j}‖+‖B_{Y,j}‖+‖B_{Z,j}‖), every n; reason: main-text Eq. (11) is the n-qubit form; phases of Pauli products cancel in g(·)g†, so divisibility by 4 plays no role; n = 1 is exactly the printed statement
--   - reading: Theorem statement silent on [pulses, H₀] → H₀ commutes with X^{⊗n}⊗I, Y^{⊗n}⊗I, Z^{⊗n}⊗I; reason: standing assumption Eq. (7) (p. 3): every pulse commutes with H₀; without it D ≠ U₀ already at H_SB = 0
--   - encoding: H_SB Hermitian (a Hamiltonian) → each B_{α,j} Hermitian; reason: the Pauli decomposition is unique, so H_SB is Hermitian exactly when every B_{α,j} is
--   - encoding: D = ∏_{ℓ=0}^{L−1} g_ℓ e^{−i(H₀+H_SB)τ} g_ℓ† (order of the product not specified) → D = F_{L−1}⋯F₀ (interval ℓ = 0 acts first); reason: this is the order of the toggling frame V(t) = g_ℓ H_SB g_ℓ† on [ℓτ,(ℓ+1)τ) used in (S124)-(S125), (S57), (S68)
--   - generalization: H₀ = H_S⊗I_B + I_S⊗H_B (p. 2, Eq. (6)) → any Hermitian H₀ on H_S⊗H_B commuting with X^{⊗n}⊗I, Y^{⊗n}⊗I, Z^{⊗n}⊗I; reason: the statement and its proof use only Hermiticity, β = ‖H₀‖ and the commutation of the pulses with H₀; every H_S⊗I_B + I_S⊗H_B is such an H₀, so the item specializes to the printed claim
-- source:
--   C. Yi, L. Kim, M. Marvian, Faster Randomized Dynamical Decoupling, arXiv:2409.18369v2, Theorem S4, SM p. 8 (PDF p. 15)

import Mathlib
import Definitions.hex_a8.hex_de.Def_FasterRandDD_Evolution
import Definitions.hex_42.hex_c8.Def_FasterRandDD_Pauli
import Definitions.hex_af.hex_4f.Def_FasterRandDD_DD
import Definitions.hex_4e.hex_43.Def_FasterRandDD_Protocols

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

/-!
Theorem S4 (Rigorous performance bound on CDD; derivation of Eq. (11)) — Yi, Kim, Marvian,
*Faster Randomized Dynamical Decoupling*, arXiv:2409.18369v2, SM p. 8, Eq. (S71); main text
p. 3, Eq. (11) (PDF pp. 3, 15).

`n` system qubits (main-text Eq. (11); the SM statement is `n = 1`), a finite bath with basis `b`,
`H_SB = Σ_j (X_j ⊗ B_{X,j} + Y_j ⊗ B_{Y,j} + Z_j ⊗ B_{Z,j})` with Hermitian `B`'s,
`J = Σ_j (‖B_{X,j}‖ + ‖B_{Y,j}‖ + ‖B_{Z,j}‖)`, Hermitian `H₀` commuting with
`X^{⊗n}, Y^{⊗n}, Z^{⊗n}` (Eq. (7)), `β = ‖H₀‖`, `K ≥ 1`, `τ ≥ 0`, `T = 4^K τ`, and `D` the CDD_K
propagator: Eq. (6) with `L = 4^K` and the digit-product frames `g_ℓ = g_{ℓ_{K-1}} ⋯ g_{ℓ₀}`.
-/

namespace FasterRandDD

theorem theorem_S4 {n : ℕ} {b : Type} [Fintype b] [DecidableEq b]
    (B : Fin n → Fin 3 → Matrix b b ℂ) (hB : ∀ j α, (B j α).IsHermitian)
    (H0 : Matrix (Qubits n × b) (Qubits n × b) ℂ) (hH0 : H0.IsHermitian)
    (hcomm : ∀ α : Fin 4, Commute H0 (liftSys b (globalPauli n α)))
    (K : ℕ) (hK : 1 ≤ K) (τ : ℝ) (hτ : 0 ≤ τ) :
    let J := couplingStrength B
    let β := ‖H0‖
    let T : ℝ := 4 ^ K * τ
    let D := ddPropagator H0 (localCoupling B) (cddFrame n K) (fun _ => τ)
    ‖D - freeEvol H0 T‖ ≤
      T * (2 * β) ^ K * J * 2 ^ (K * (K - 1) + 1) * τ ^ K +
        (2 * J * T + J * T ^ 2 * (2 * β + J)) * J * τ := by sorry
