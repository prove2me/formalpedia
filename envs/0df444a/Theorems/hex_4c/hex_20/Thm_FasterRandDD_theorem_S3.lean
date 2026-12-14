-- Prove2me | Theorems.hex_4c.hex_20.Thm_FasterRandDD_theorem_S3
-- name    : FasterRandDD.theorem_S3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:19.007963+00:00
-- url     : https://prove2.me/theorems/4c203723-8439-5e29-8051-5b23fd851c84
-- title:
--   Theorem S3 — XY8 bound ‖D − U₀‖ ≤ 128Jβ²τ³ + 96(2β+J)J²τ³
-- statement:
--   Let the system be $n$ qubits and the bath finite-dimensional, $H_{SB}=\sum_{j}(X_j\otimes B_{X,j}+Y_j\otimes B_{Y,j}+Z_j\otimes B_{Z,j})$ with Hermitian $B$'s, $J=\sum_j(\|B_{X,j}\|+\|B_{Y,j}\|+\|B_{Z,j}\|)$, $H_0$ Hermitian and commuting with $X^{\otimes n},Y^{\otimes n},Z^{\otimes n}$ (acting on the system), $\beta=\|H_0\|$, $\tau\ge0$, $T=8\tau$. Let $D$ be the XY8 propagator (Eq. (6) with frames $(I,X,Y,Z,Z,Y,X,I)^{\otimes n}$) and $U_0=e^{-iH_0T}$. Then
--   $$\|D-U_0\|\le128J\beta^2\tau^3+96(2\beta+J)J^2\tau^3 .$$
--
--   Differences from the source:
--   - generalization: one system qubit (SM statement: H_SB = X⊗B_X + Y⊗B_Y + Z⊗B_Z, J = ‖B_X‖+‖B_Y‖+‖B_Z‖) → n system qubits, H_SB = Σ_j (X_j⊗B_{X,j} + Y_j⊗B_{Y,j} + Z_j⊗B_{Z,j}), J = Σ_j (‖B_{X,j}‖+‖B_{Y,j}‖+‖B_{Z,j}‖), any n; reason: the main-text form (Example before Eq. (11), p. 3); n = 1 is exactly the printed statement
--   - reading: Theorem statement silent on [pulses, H₀] → H₀ commutes with X^{⊗n}⊗I, Y^{⊗n}⊗I, Z^{⊗n}⊗I; reason: standing assumption Eq. (7) (p. 3): every pulse commutes with H₀; without it D ≠ U₀ already at H_SB = 0
--   - encoding: the XY8 pulse string (S56) with G = {I,X,Y,Z}^{⊗n}, L = 8, τ_ℓ = τ (S58) → Eq. (6) with frames (I,X,Y,Z,Z,Y,X,I)^{⊗n}; reason: these frames give exactly the toggling-frame signs (S60)-(S63) the proof uses; the pulse string (S56) is a relabelled version with the same norm bound
--   - encoding: H_SB Hermitian (a Hamiltonian) → each B_{α,j} Hermitian; reason: the Pauli decomposition is unique, so H_SB is Hermitian exactly when every B_{α,j} is
--   - encoding: D = ∏_{ℓ=0}^{L−1} g_ℓ e^{−i(H₀+H_SB)τ} g_ℓ† (order of the product not specified) → D = F_{L−1}⋯F₀ (interval ℓ = 0 acts first); reason: this is the order of the toggling frame V(t) = g_ℓ H_SB g_ℓ† on [ℓτ,(ℓ+1)τ) used in (S124)-(S125), (S57), (S68)
--   - generalization: H₀ = H_S⊗I_B + I_S⊗H_B (p. 2, Eq. (6)) → any Hermitian H₀ on H_S⊗H_B commuting with X^{⊗n}⊗I, Y^{⊗n}⊗I, Z^{⊗n}⊗I; reason: the statement and its proof use only Hermiticity, β = ‖H₀‖ and the commutation of the pulses with H₀; every H_S⊗I_B + I_S⊗H_B is such an H₀, so the item specializes to the printed claim
-- source:
--   C. Yi, L. Kim, M. Marvian, Faster Randomized Dynamical Decoupling, arXiv:2409.18369v2, Theorem S3, SM p. 8 (PDF p. 15)

import Mathlib
import Definitions.hex_a8.hex_de.Def_FasterRandDD_Evolution
import Definitions.hex_42.hex_c8.Def_FasterRandDD_Pauli
import Definitions.hex_af.hex_4f.Def_FasterRandDD_DD
import Definitions.hex_4e.hex_43.Def_FasterRandDD_Protocols

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

/-!
Theorem S3 (Rigorous performance bound on XY8) — Yi, Kim, Marvian, *Faster Randomized
Dynamical Decoupling*, arXiv:2409.18369v2, SM p. 8, Eq. (S59) (PDF p. 15).

`n` system qubits (the printed statement is `n = 1`), a finite bath with basis `b`,
`H_SB = Σ_j (X_j ⊗ B_{X,j} + Y_j ⊗ B_{Y,j} + Z_j ⊗ B_{Z,j})` with Hermitian `B`'s,
`J = Σ_j (‖B_{X,j}‖ + ‖B_{Y,j}‖ + ‖B_{Z,j}‖)`, Hermitian `H₀` commuting with the pulses
`X^{⊗n}, Y^{⊗n}, Z^{⊗n}` (acting as `σ^{⊗n} ⊗ I_B`), `β = ‖H₀‖`, interval `τ ≥ 0`, `T = 8τ`,
and `D` the XY8 propagator: Eq. (6) with frames `(I, X, Y, Z, Z, Y, X, I)^{⊗n}`.
-/

namespace FasterRandDD

theorem theorem_S3 {n : ℕ} {b : Type} [Fintype b] [DecidableEq b]
    (B : Fin n → Fin 3 → Matrix b b ℂ) (hB : ∀ j α, (B j α).IsHermitian)
    (H0 : Matrix (Qubits n × b) (Qubits n × b) ℂ) (hH0 : H0.IsHermitian)
    (hcomm : ∀ α : Fin 4, Commute H0 (liftSys b (globalPauli n α)))
    (τ : ℝ) (hτ : 0 ≤ τ) :
    let J := couplingStrength B
    let β := ‖H0‖
    let D := ddPropagator H0 (localCoupling B) (xy8Frames n) (fun _ => τ)
    ‖D - freeEvol H0 (8 * τ)‖ ≤ 128 * J * β ^ 2 * τ ^ 3 + 96 * (2 * β + J) * J ^ 2 * τ ^ 3 := by sorry
