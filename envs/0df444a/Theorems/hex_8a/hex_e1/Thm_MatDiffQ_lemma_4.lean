-- Prove2me | Theorems.hex_8a.hex_e1.Thm_MatDiffQ_lemma_4
-- name    : MatDiffQ.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:18:29.954274+00:00
-- url     : https://prove2.me/theorems/8ae17bea-2199-5c96-8244-4fe42fceb282
-- title:
--   Lemma 4 — ‖B‖ ≤ ‖(‖B_mn‖)_mn‖ for block matrices
-- statement:
--   Let $B$ be a block matrix with $N\times N$ blocks $B_{mn}$ indexed by a finite set, and $\bar B$ the matrix with entries $\bar B_{mn}=\|B_{mn}\|$. Then $\|B\|\le\|\bar B\|$ (spectral norms).
--
--   Differences from the source:
--   - encoding: B ∈ C^{LN×LN}, blocks indexed by 1..L → blocks indexed by an arbitrary finite type κ, entries by ι; reason: relabeling of indices; same instances
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Lemma 4, p. 10

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic

open scoped Matrix

namespace MatDiffQ

/-- **Lemma 4** (Spectral norm bound for block matrices; arXiv:2605.16195v1, p. 10). Let `B` be
a block matrix with blocks `B_{mn}` (`m, n` in a finite block index set, each block an
`N × N` matrix) and let `B̄` be the matrix with entries `B̄_{mn} = ‖B_{mn}‖`. Then
`‖B‖ ≤ ‖B̄‖` (spectral norms). -/
theorem lemma_4 {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (B : Matrix (κ × ι) (κ × ι) ℂ) :
    specNorm B ≤
      specNorm (Matrix.of fun m n : κ =>
        ((specNorm (Matrix.of fun i j : ι => B (m, i) (n, j)) : ℝ) : ℂ)) := by sorry

end MatDiffQ
