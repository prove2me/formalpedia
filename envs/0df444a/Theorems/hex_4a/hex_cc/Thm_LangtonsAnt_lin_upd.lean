-- Prove2me | Theorems.hex_4a.hex_cc.Thm_LangtonsAnt_lin_upd
-- name    : LangtonsAnt.lin_upd
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:25.397254+00:00
-- url     : https://prove2.me/theorems/4acc30b0-91d6-53c7-b2f2-11f8dbb4cb82
-- title:
--   Single-parameter update law for box linear combinations
-- statement:
--   Let $\nu : \mathbb{N} \to \mathbb{N}$ be a parameter assignment, $i_0, x \in \mathbb{N}$ a parameter index and replacement value, $vs : \mathrm{List}\;\mathrm{Cell}$ a list of shift vectors, and $m \in \mathbb{N}$ the starting parameter index. Updating $\nu$ at $i_0$ to $x$ satisfies
--
--   $$\mathrm{lin}\;(\mathrm{upd}\;\nu\;i_0\;x)\;m\;vs + \mathrm{Cell.nsmul}\;(\nu\;i_0)\;(\mathrm{vecOf}\;m\;vs\;i_0) = \mathrm{lin}\;\nu\;m\;vs + \mathrm{Cell.nsmul}\;x\;(\mathrm{vecOf}\;m\;vs\;i_0),$$
--
--   where $\mathrm{vecOf}\;m\;vs\;i_0$ is the vector assigned to index $i_0$ (or $(0,0)$ if $i_0$ does not occur in $[m, m + |vs|)$).
--
--   This expresses single-coordinate parameter changes in box linear combinations without invoking subtraction on $\mathbb{N}$.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.KidsParam` (lines 83–116).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/KidsParam.lean#L83-L116

import Definitions.hex_1a.hex_ed.Def_LangtonsAnt_KidsParam
open LangtonsAnt

theorem LangtonsAnt.lin_upd (ν : Nat → Nat) (i₀ x : Nat) : ∀ (vs : List Cell) (m : Nat),
    lin (upd ν i₀ x) m vs + Cell.nsmul (ν i₀) (vecOf m vs i₀) = lin ν m vs + Cell.nsmul x (vecOf m vs i₀) := by sorry
