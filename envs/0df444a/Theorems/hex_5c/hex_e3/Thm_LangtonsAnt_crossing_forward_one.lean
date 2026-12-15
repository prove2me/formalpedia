-- Prove2me | Theorems.hex_5c.hex_e3.Thm_LangtonsAnt_crossing_forward_one
-- name    : LangtonsAnt.crossing_forward_one
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:36.569176+00:00
-- url     : https://prove2.me/theorems/5ce35985-a4b9-5c63-b941-9f19be847ca4
-- title:
--   One-period forward crossing absorbs a stretch across a block
-- statement:
--   Let $L : \mathrm{Leveling}$, $P \in \mathbb{N}$ with $P > 0$, $\sigma : \mathrm{State}$, and seams $s, s' \in \mathbb{Z}$. Assume $\mathrm{CrossForward}(L, P, \sigma, s, s')$, meaning that over $P$ steps from $\sigma$: $(\mathrm{run}(P, \sigma)).\mathrm{pos} = \sigma.\mathrm{pos} + L.u$; $(\mathrm{run}(P, \sigma)).\mathrm{dir} = \sigma.\mathrm{dir}$; for all $i < P$, $s + 4 \le L.\mathrm{lev}((\mathrm{run}(i, \sigma)).\mathrm{pos}) \le s' - 5$; $\sigma.\mathrm{col}(z) = \sigma.\mathrm{col}(z - L.u)$ for all $z$ with $s \le L.\mathrm{lev}(z) < s + 4$; and $(\mathrm{run}(P, \sigma)).\mathrm{col}(z + L.u) = \sigma.\mathrm{col}(z)$ for all $z$ with $s \le L.\mathrm{lev}(z) < s' - 4$. Then executing $P$ steps from the state stretched at the front seam $s'$ produces the state stretched at the wake seam $s$:
--
--   $$\mathrm{run}(P, \mathrm{stretch}(L, s', \sigma)) = \mathrm{stretch}(L, s, \sigma).$$
--
--   This is the single-period core (Steps 1 and 2) of Lemma 3.4(a), showing how one forward highway block moves an inserted period behind the ant.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Stretch` (lines 427–450).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Stretch.lean#L427-L450

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
open LangtonsAnt

theorem LangtonsAnt.crossing_forward_one {L : Leveling} {P : Nat} {σ : State} {s s' : Int} (hP : 0 < P)
    (h : CrossForward L P σ s s') : run P (stretch L s' σ) = stretch L s σ := by sorry
