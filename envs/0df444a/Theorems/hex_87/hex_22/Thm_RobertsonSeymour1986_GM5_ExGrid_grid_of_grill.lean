-- Prove2me | Theorems.hex_87.hex_22.Thm_RobertsonSeymour1986_GM5_ExGrid_grid_of_grill
-- name    : RobertsonSeymour1986.GM5.ExGrid.grid_of_grill
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:28:20.479744+00:00
-- url     : https://prove2.me/theorems/87227cc4-0aed-59de-8c34-e46dfaee1272
-- title:
--   A large grill contains an $r\times r$ grid minor
-- statement:
--   Let $r\ge2$, $N\ge r^r+1$ and $D\ge r^2N^r$. Every $(N,D)$-grill $\Gamma$ (a graph on $\{0,\dots,N-1\}\times\{0,\dots,D-1\}$ in which $(s,n)$ is adjacent to $(s,n+1)$ and every column $\{(s,n):s<N\}$ induces a connected subgraph) has the $r\times r$ grid as a minor.
--
--   The proof selects in many columns the same $r$ rows that can be joined consecutively inside the column, and uses those column paths as vertical edges between horizontal row segments, as in Lemma 8 of Diestel–Jensen–Gorbunov–Thomassen.
-- source:
--   Diestel, Jensen, Gorbunov, Thomassen, Highly connected sets and the excluded grid theorem, J. Combin. Theory Ser. B 75 (1999) 61-73, Lemmas 7 and 8; grills as in Leaf-Seymour, Tree-width and planar minors, JCTB 111 (2015), Section 2.

import Mathlib
import Definitions.hex_75.hex_f5.Def_RobertsonSeymour1986_GM5_IsMinor
import Definitions.hex_54.hex_22.Def_RobertsonSeymour1986_GM5_grid
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs

namespace RobertsonSeymour1986.GM5.ExGrid

theorem grid_of_grill (r : ℕ) (hr : 2 ≤ r) {N D : ℕ} (hN : r ^ r + 1 ≤ N) (hD : r ^ 2 * N ^ r ≤ D)
    (Γ : SimpleGraph (Fin N × Fin D)) (hΓ : IsGrill Γ) : IsMinor (grid r) Γ := by sorry

end RobertsonSeymour1986.GM5.ExGrid
