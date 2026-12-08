-- Prove2me | Theorems.hex_bc.hex_2e.Thm_FermiLeeYang_eq_33
-- name    : FermiLeeYang.eq_33
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:32.201485+00:00
-- url     : https://prove2.me/theorems/bc2e16a4-fc0e-5636-91a8-da13015b51db
-- title:
--   Eq. (33) — $\mathcal Z_\epsilon(H_0,u)^2=e^{-\beta\mathrm{Tr}A}\det\mathfrak D(u)$ with $\beta=\epsilon M$
-- statement:
--   Let $A$ be Hermitian and $B$ antisymmetric ($N\times N$), $\epsilon>0$, $M\ge1$ and $u\in\mathbb C^{N\times M}$ arbitrary (zero entries allowed). Then $\mathcal Z_\epsilon(H_0,u)^2=e^{-\epsilon M\,\mathrm{Tr}A}\det\mathfrak D(u)$, where $\mathfrak D$ is the $M\times M$ block matrix with $2N\times2N$ blocks $F_m=\mathrm{diag}(1_N,u_{\cdot,m})$ on the diagonal, $-WE_{m+1}$ at $(m,m+1)$ for $m<M-1$, $WE_0$ at $(M-1,0)$ and zero elsewhere (for $M=1$: $\mathfrak D=F_0+WE_0$), $W=e^{-\epsilon Q}$, $Q=\begin{pmatrix}A&B\\B^\dagger&-A^*\end{pmatrix}$, $E_m=\mathrm{diag}(u_{\cdot,m},1_N)$.
--
--   Differences from the source:
--   - generalization: A ⪰ 0 (the standing hypothesis of Section 2) → A Hermitian; reason: the identity does not use positivity (the derivation (28)–(32) uses only Q = Q†); PSD matrices are Hermitian
--   - encoding: 𝔇 with block rows m and Nambu order ψ† = (a†, a) of (29); β = ϵM → 𝔇 indexed by Fin M × (Fin N ⊕ Fin N), block (m, m+1 mod M) with sign −1 except +1 at m = M − 1; for M = 1 the corner and diagonal blocks are added; e^{−βTr A} written e^{−ϵM Tr A}; reason: the paper's block matrix; at M = 1 the printed corner block and diagonal block occupy the same position
--   - encoding: ϵ := β/M → ϵ any positive real, M ≥ 1; reason: both sides depend on ϵ and M only
--   - encoding: fermion modes with canonical anticommutation relations on the Fock space → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2 (1 = occupied); labelled modes through an arbitrary ordering e : ι ≃ Fin N, quantified over every ordering; reason: any ordering gives a unitarily equivalent CAR representation; the statement holds for each one
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Eq. (33) (determinant formula for Z_ϵ(H0, u)²), p. 10

import Definitions.hex_9a.hex_79.Def_FermiLeeYang_Trotter
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Eq. (33)** (determinant formula). For Hermitian `A`, antisymmetric `B`, every `ϵ > 0`, every
`M ≥ 1` and every `u ∈ ℂ^{N×M}` (zero entries allowed):
`𝒵_ϵ(H₀, u)² = e^{−β Tr A} det 𝔇(u)` with `β = ϵM` and `𝔇` the block matrix of Eq. (33)
(arXiv:2609.23942v2, Eq. (33), p. 10). -/
theorem eq_33 {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (hB : Bᵀ = -B)
    (ϵ : ℝ) (hϵ : 0 < ϵ) (M : ℕ) (hM : 1 ≤ M) (u : Fin N → Fin M → ℂ) :
    trotterFree A B ϵ M u ^ 2 =
      Complex.exp (-((ϵ * M : ℝ) : ℂ) * A.trace) * (frakD A B ϵ M u).det := by sorry

end FermiLeeYang
