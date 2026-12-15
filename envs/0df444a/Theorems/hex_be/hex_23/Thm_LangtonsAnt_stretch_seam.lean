-- Prove2me | Theorems.hex_be.hex_23.Thm_LangtonsAnt_stretch_seam
-- name    : LangtonsAnt.stretch_seam
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:36.187656+00:00
-- url     : https://prove2.me/theorems/be23691c-544c-51cb-b92d-3dc4a7b90b78
-- title:
--   Seam invariance of one-period stretching across a periodic band
-- statement:
--   Let $L : \mathrm{Leveling}$, $s, s' \in \mathbb{Z}$ with $s \le s'$, and $\sigma : \mathrm{State}$. Suppose the coloring of $\sigma$ is $L.u$-periodic on the level band $[s, s')$, meaning $\forall z,\; s \le L.\mathrm{lev}(z) < s' \implies \sigma.\mathrm{col}(z) = \sigma.\mathrm{col}(z - L.u)$, and the ant lies outside $[s, s')$, i.e., $L.\mathrm{lev}(\sigma.\mathrm{pos}) < s \lor s' \le L.\mathrm{lev}(\sigma.\mathrm{pos})$. Then stretching once at $s$ equals stretching once at $s'$:
--
--   $$\mathrm{stretch}(L, s, \sigma) = \mathrm{stretch}(L, s', \sigma).$$
--
--   This one-period version of Lemma 3.3 allows a stretch seam to slide freely across any periodic region devoid of the ant.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 279–295).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L279-L295

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.stretch_seam (L : Leveling) (s s' : Int) (σ : State) (hs : s ≤ s')
    (hper : ∀ z, s ≤ L.lev z → L.lev z < s' → σ.col z = σ.col (z - L.u))
    (hant : L.lev σ.pos < s ∨ s' ≤ L.lev σ.pos) :
    stretch L s σ = stretch L s' σ := by sorry
