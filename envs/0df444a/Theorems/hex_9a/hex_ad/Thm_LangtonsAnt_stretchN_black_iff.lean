-- Prove2me | Theorems.hex_9a.hex_ad.Thm_LangtonsAnt_stretchN_black_iff
-- name    : LangtonsAnt.stretchN_black_iff
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:04.142215+00:00
-- url     : https://prove2.me/theorems/9aad4b05-f188-5e27-84dc-781c28b5e3ba
-- title:
--   Exact image of black cells under $n$-period stretching with white fill
-- statement:
--   Let $L : \mathrm{Leveling}$, $s \in \mathbb{Z}$, $n \in \mathbb{N}$, and $\sigma : \mathrm{State}$. Suppose the four-level fill period below the seam is entirely white: $\forall z,\; s - 4 \le L.\mathrm{lev}(z) < s \implies \sigma.\mathrm{col}(z) = \mathrm{false}$. Writing $\mathrm{moveCell}(L, s, n, z)$ for $z$ when $L.\mathrm{lev}(z) < s$ and $z + n \cdot L.u$ otherwise, a cell $y \in \mathbb{Z}^2$ is black in $\mathrm{stretchN}(L, s, n, \sigma)$ if and only if it is the image of a black cell of $\sigma$ under $\mathrm{moveCell}$:
--
--   $$(\mathrm{stretchN}(L, s, n, \sigma)).\mathrm{col}(y) = \mathrm{true} \iff \exists z \in \mathbb{Z}^2,\; \sigma.\mathrm{col}(z) = \mathrm{true} \;\land\; \mathrm{moveCell}(L, s, n, z) = y.$$
--
--   This identifies white-fill stretched states with parametric families obtained by shifting black cells above the seam without introducing new black cells in the inserted gap.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 1945–1970).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L1945-L1970

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.stretchN_black_iff (L : Leveling) (s : Int) (n : Nat) (σ : State)
    (hw : ∀ z, s - 4 ≤ L.lev z → L.lev z < s → σ.col z = false) (y : Cell) :
    (stretchN L s n σ).col y = true ↔ ∃ z, σ.col z = true ∧ moveCell L s n z = y := by sorry
