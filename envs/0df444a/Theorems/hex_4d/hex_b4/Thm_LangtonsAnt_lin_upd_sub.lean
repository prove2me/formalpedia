-- Prove2me | Theorems.hex_4d.hex_b4.Thm_LangtonsAnt_lin_upd_sub
-- name    : LangtonsAnt.lin_upd_sub
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:25.298118+00:00
-- url     : https://prove2.me/theorems/4db4c834-a6ba-5bc2-9847-6843926948b9
-- title:
--   Decrement law for box linear combinations
-- statement:
--   Let $\nu : \mathbb{N} \to \mathbb{N}$ be a parameter assignment, $i_0, j \in \mathbb{N}$ with $j \le \nu\;i_0$, $vs : \mathrm{List}\;\mathrm{Cell}$ a list of shift vectors, and $m \in \mathbb{N}$ the starting parameter index. Lowering parameter $i_0$ by $j$ shifts the linear combination by $j$ times its vector:
--
--   $$\mathrm{lin}\;(\mathrm{upd}\;\nu\;i_0\;(\nu\;i_0 - j))\;m\;vs + \mathrm{Cell.nsmul}\;j\;(\mathrm{vecOf}\;m\;vs\;i_0) = \mathrm{lin}\;\nu\;m\;vs.$$
--
--   This identity underpins the parameter-splitting change of variables that converts bounded crossing-block indices into free non-negative box parameters.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.KidsParam` (lines 118–131).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/KidsParam.lean#L118-L131

import Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam
open LangtonsAnt

theorem LangtonsAnt.lin_upd_sub (ν : Nat → Nat) (i₀ j : Nat) (hj : j ≤ ν i₀) (vs : List Cell) (m : Nat) :
    lin (upd ν i₀ (ν i₀ - j)) m vs + Cell.nsmul j (vecOf m vs i₀) = lin ν m vs := by sorry
