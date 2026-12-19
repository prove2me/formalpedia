-- Prove2me | Theorems.hex_72.hex_3a.Thm_Gram_optimal_compress
-- name    : Gram.optimal_compress
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-19T08:45:13.765704+00:00
-- url     : https://prove2.me/theorems/723a68ca-b2e9-5cfc-9cec-77342e484019
-- title:
--   An optimal law can be carried by at most binom(d+2k-1,2k) atoms
-- statement:
--   If $(q,Y)$ is an optimal law for $(l,b,L)$ with finitely many atoms, then there is an optimal law with the same $(l,b,L)$ and same order-$2k$ moment tensor whose atom index set is $\mathrm{Sym}^{2k}(I)$, of cardinality $\binom{d+2k-1}{2k}$. Proof idea: atoms lie on $r_b=1$; the mass and the second moment $\sum q\,r_b^{k-1}YY^T$ are linear in the degree-$2k$ moment tensor, so conic Caratheodory in the space of symmetric $2k$-tensors (dimension $\binom{d+2k-1}{2k}$) reduces the support.
-- source:
--   child lemma of Gram.MatrixProof.main

import Definitions.hex_52.hex_4d.Def_GramFrameFiniteModel

theorem Gram.optimal_compress {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] (k : ℕ) (hk : 2 ≤ k) {l b : I → ℝ} {L : ℝ} {q : T → ℝ} {Y : T → I → ℝ}
    (h : Gram.Optimal k l b L q Y) :
    ∃ (q' : Sym I (2*k) → ℝ) (Y' : Sym I (2*k) → I → ℝ), Gram.Optimal k l b L q' Y' := by sorry
