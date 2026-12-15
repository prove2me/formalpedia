-- Prove2me | Theorems.hex_7f.hex_6e.Thm_LangtonsAnt_stack_pos
-- name    : LangtonsAnt.stack_pos
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:04.631511+00:00
-- url     : https://prove2.me/theorems/7f6e712c-3ed7-5340-859d-07ebf9d0dc0e
-- title:
--   Ant position under a stack of corridor stretches
-- statement:
--   For any list of stretch layers $\mathrm{As} : \mathrm{List}\;\mathrm{Layer}$ (each layer $A = \langle A.L, A.s, A.n \rangle$ specifying a leveling, seam, and period count) and any state $\sigma : \mathrm{State}$, the ant's position in the stacked state $\mathrm{stack}(\mathrm{As}, \sigma)$ (applying the last layer first and the head layer last) equals the image of $\sigma.\mathrm{pos}$ under the composed cell map $\mathrm{mvs}(\mathrm{As})$:
--
--   $$(\mathrm{stack}(\mathrm{As}, \sigma)).\mathrm{pos} = \mathrm{mvs}(\mathrm{As}, \sigma.\mathrm{pos}).$$
--
--   This extends the single-stretch position formula to arbitrary multi-corridor stacks.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.StretchMany` (lines 104–108).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L104-L108

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt

theorem LangtonsAnt.stack_pos : ∀ (As : List Layer) (σ : State), (stack As σ).pos = mvs As σ.pos := by sorry
