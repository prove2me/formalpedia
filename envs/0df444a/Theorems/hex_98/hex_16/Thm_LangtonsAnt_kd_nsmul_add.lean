-- Prove2me | Theorems.hex_98.hex_16.Thm_LangtonsAnt_kd_nsmul_add
-- name    : LangtonsAnt.kd_nsmul_add
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:30.622229+00:00
-- url     : https://prove2.me/theorems/98164858-fced-5f5c-94c4-f77a4bcda6d9
-- title:
--   Additivity of natural scalar multiplication on lattice cells
-- statement:
--   For all natural numbers $a, b \in \mathbb{N}$ and every lattice vector $w : \mathrm{Cell}$ in $\mathbb{Z}^2$,
--
--   $$\mathrm{Cell.nsmul}\;(a + b)\;w = \mathrm{Cell.nsmul}\;a\;w + \mathrm{Cell.nsmul}\;b\;w.$$
--
--   This algebraic law supports splitting and recombining parameter multiples when reparameterizing box cells and highway shifts.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.KidsParam` (lines 28–34).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/KidsParam.lean#L28-L34

import Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam
open LangtonsAnt

theorem LangtonsAnt.kd_nsmul_add (a b : Nat) (w : Cell) :
    Cell.nsmul (a + b) w = Cell.nsmul a w + Cell.nsmul b w := by sorry
