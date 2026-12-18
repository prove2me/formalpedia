-- Prove2me | Theorems.hex_4e.hex_2d.Thm_OptLindbladSim_lemma_5_1
-- name    : OptLindbladSim.lemma_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:27.982205+00:00
-- url     : https://prove2.me/theorems/4e2d869c-9e64-59b2-870e-f454e292fcff
-- title:
--   Lemma 5.1 — reuse error identity W_J − P_N = S_01 g_N(S_11) Γ, for every S and Γ satisfying (62)
-- statement:
--   Let $S$ be an operator on $P\oplus K$ ($P$ public, $K$ private, finite-dimensional), $\psi\mapsto\psi_0$ a linear map $\mathcal H_S\to P$, $\Gamma:\mathcal H_S\to K$ and $W:\mathcal H_S\to P$ with $S(\psi_0\oplus\Gamma\psi)=W\psi\oplus\Gamma\psi$ for every $\psi$ (62). For every $N\ge1$ and every unitary $F_N$ with $F_N|0\rangle=N^{-1/2}\sum_{\ell<N}|\ell\rangle$, the reuse map $P_N=\jmath_{\rm out}^\dagger U_N\jmath_{\rm in}$ of (67)-(68) satisfies $W-P_N=S_{01}\,g_N(S_{11})\,\Gamma$ (71). For the transducer of Proposition 4.1 ($W=W_J$) this is the paper's statement.
--
--   Differences from the source:
--   - generalization: S the transducer (65) on H_J ⊕ K with its catalyst Γ (61) and W_J → any operator S on P ⊕ K, any embedding ψ ↦ ψ_0, any Γ and W with S(ψ_0 ⊕ Γψ) = Wψ ⊕ Γψ; reason: the proof (p. 24) uses only (62) and the block form (69); Proposition 4.1 supplies (62) for the paper's S, Γ, W_J
--   - encoding: vector identities "for every ψ" → matrix identities between the corresponding linear maps (Matrix.fromRows stacks the components of a direct sum); reason: a linear identity holds for every ψ exactly when the matrices agree
--   - encoding: g_N(S_11) → Polynomial.aeval (S_11) (g_N) with g_N = N^{-1} Σ_{k<N} ζ^k in ℝ[ζ]; reason: polynomial evaluation at a matrix
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Lemma 5.1, p. 24

import Definitions.hex_c0.hex_6c.Def_OptLindbladSim_Reuse
import Definitions.hex_16.hex_a4.Def_OptLindbladSim_Polynomials

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- Lemma 5.1 (Approximation error of `P_N`), arXiv:2609.18757v2, p. 24, for every operator `S` on
a public space `P` and a private space `K` with a catalyst `Γ` satisfying (62),
`S(ψ_0 ⊕ Γψ) = Wψ ⊕ Γψ`: for every `N ≥ 1` and every unitary `F_N` with
`F_N|0⟩ = N^{−1/2} Σ_ℓ |ℓ⟩`, the reuse map `P_N` of (68) satisfies `W − P_N = S_01 g_N(S_11) Γ` (71). -/
theorem lemma_5_1 {P K ι : Type} [Fintype P] [Fintype K] [Fintype ι] [DecidableEq P]
    [DecidableEq K] [DecidableEq ι] (S : Op (P ⊕ K)) (e0 : Matrix P ι ℂ) (Γ : Matrix K ι ℂ)
    (W : Matrix P ι ℂ) (hS : S * Matrix.fromRows e0 Γ = Matrix.fromRows W Γ) (N : ℕ) (hN : 1 ≤ N)
    (F : Op (Fin N)) (hF : IsUniformPrep F) :
    W - reuseP S e0 F = blk01 S * (Polynomial.aeval (blk11 S) (gPoly N) * Γ) := by sorry

end OptLindbladSim
