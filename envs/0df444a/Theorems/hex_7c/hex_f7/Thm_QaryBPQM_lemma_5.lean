-- Prove2me | Theorems.hex_7c.hex_f7.Thm_QaryBPQM_lemma_5
-- name    : QaryBPQM.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:02.565513+00:00
-- url     : https://prove2.me/theorems/7cf71516-dbb8-5189-bb04-af2058d79c9e
-- title:
--   Lemma 5 — Fourier vectors diagonalize every circulant matrix
-- statement:
--   Let $q\ge2$ and let $G$ be a complex circulant $q\times q$ matrix indexed by $\mathbb Z_q$, so $G_{i,j}=g_{j-i}$ with first row $g=G_{0,:}$. For every $m\in[q]$ the Fourier vector $|v_m\rangle$, $\langle j|v_m\rangle=\omega^{jm}/\sqrt q$, is an eigenvector of $G$:
--   $$G\,|v_m\rangle=\lambda_m\,|v_m\rangle,\qquad \lambda_m=\sum_{j\in[q]}g_j\,\omega^{jm}.$$
--
--   This fixes the ordering of the eigen list used throughout the paper: $\lambda_m$ is the eigenvalue on the $m$-th Fourier vector.
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - generalization: G is the Gram matrix of a symmetric q-ary PSC → G is any complex circulant matrix; reason: the proof uses only circulance (Appendix B-A); Gram matrices of symmetric PSCs are circulant by Definition 4
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Lemma 5 (PDF p. 2; proof Appendix B-A, PDF p. 7)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Lemma 5 (PDF p. 2; proof Appendix B-A, PDF p. 7): for `m ∈ [q]` the Fourier
vector `|v_m⟩` is an eigenvector of the circulant matrix `G`, `G|v_m⟩ = λ_m|v_m⟩` with
`λ_m = Σ_{j ∈ [q]} g_j ω^{jm}`, `g = G_{0,:}`. Stated for every complex circulant matrix (the paper
applies it to Gram matrices). -/
theorem lemma_5 {q : ℕ} [NeZero q] (hq : 2 ≤ q) (G : Matrix (ZMod q) (ZMod q) ℂ)
    (hG : IsCirculantMat G) (m : ZMod q) :
    G *ᵥ fourierFn q m = eigenList G m • fourierFn q m := by sorry

end QaryBPQM
