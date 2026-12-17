-- Prove2me | Theorems.hex_a9.hex_da.Thm_SparseWinLose_theorem_2
-- name    : SparseWinLose.theorem_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:50:18.083152+00:00
-- url     : https://prove2.me/theorems/a9da69ca-c511-5eb8-82b1-35fea1e2ae6a
-- title:
--   Theorem 2: $\varepsilon$-ReBimatrix$(m)$ is PPAD-hard for every $\varepsilon<1/(48m)$
-- statement:
--   For every approximation $\varepsilon:\mathbb N\to\mathbb R$ with $0<\varepsilon(m)<1/(48m)$ for every $m\ge1$, finding an $\varepsilon(m)$-WSNE of an $m\times m$ bimatrix game in the class of Definition 5.2 (3-sparse, $\{0,1,2,8\}$-valued, with the stated column and row patterns for $A$ and $B^\top$) is PPAD-hard.
--
--   Differences from the source:
--   - encoding: games and equilibria over the reals; PPAD-hardness undefined in the paper → rational games and answers coded by the published encRatMatrix / encRatVec / encRatRect; PPAD-hardness is CEPolytopeHard.PPADHard (every PPAD problem reduces by a polynomial-time search reduction); reason: Lean convention for search problems on bit strings; rational games have rational equilibria, so no instance changes
--   - reading: "ε < 1/48m" → $\varepsilon(m)<1/(48m)$, $\varepsilon$ a function of the size $m$; reason: the proof gives $\varepsilon<1/(48N)$ with $N<m$ (p. 14, PDF 16); the bound depends on $m$
--   - encoding: games of size $m$ → $m\ge1$; the hypothesis is required only for $m\ge1$; reason: there is no $0\times0$ game; Lean's $1/(48\cdot0)=0$
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Theorem 2, p. 11 (PDF 13)

import Mathlib
import Definitions.hex_5d.hex_08.Def_CEPolytopeHard_PPADHard
import Definitions.hex_ec.hex_24.Def_SparseWinLose_SearchProblems

set_option autoImplicit false

namespace SparseWinLose

/-- **Theorem 2** (arXiv:2602.18380v2, Theorem 2, p. 11 (PDF 13)): "The ε-ReBimatrix(m) problem is
PPAD-hard for all ε < 1/48m."

For every approximation `ε : ℕ → ℝ` with `0 < ε m < 1/(48m)` for every size `m ≥ 1`, the problem
`ReBimatrix ε` (find an `ε m`-WSNE of an `m × m` game of the class of Definition 5.2) is PPAD-hard.

**Formalization Note** "1/48m" is read as `1/(48m)` (proof, p. 14 (PDF 16): "ε = δ/3KN < 1/6KN =
1/48N. As m = 3n + 2 > 2n + 2 = N, we get our required result"). `ε` may depend on the size `m`,
as the bound does; `0 < ε m` is the problem's "for a given ε > 0". Sizes `m = 0` (no game) are
excluded from the hypothesis, where `1/(48·0)` is `0` in Lean. -/
theorem theorem_2 (ε : ℕ → ℝ) (hε : ∀ m : ℕ, 1 ≤ m → 0 < ε m ∧ ε m < 1 / (48 * (m : ℝ))) :
    CEPolytopeHard.PPADHard (ReBimatrix ε) := by sorry

end SparseWinLose
