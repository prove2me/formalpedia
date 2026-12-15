-- Prove2me | Theorems.hex_5e.hex_2a.Thm_LangtonsAnt_Stacked_left
-- name    : LangtonsAnt.Stacked.left
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:05.058261+00:00
-- url     : https://prove2.me/theorems/5e2a0b31-e826-5dc1-af54-603ac8f21864
-- title:
--   Prefix closure of the stacked-transparency invariant
-- statement:
--   Let $\mathrm{Bs}, \mathrm{Cs} : \mathrm{List}\;\mathrm{Layer}$ be two lists of stretch layers. Recall that $\mathrm{Stacked}(\mathrm{As})$ holds when every layer inside $\mathrm{As}$ is transparent on the four-level fill strip $[A.s - 4, A.s)$ of every layer $A$ outside it. If the concatenated stack $\mathrm{Bs} \mathbin{+\!+} \mathrm{Cs}$ is stacked, then its outer prefix $\mathrm{Bs}$ is also stacked:
--
--   $$\mathrm{Stacked}(\mathrm{Bs} \mathbin{+\!+} \mathrm{Cs}) \implies \mathrm{Stacked}(\mathrm{Bs}).$$
--
--   This allows multi-corridor proofs to split a stack at an active layer and retain the `Stacked` invariant on the outer layers.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.StretchMany` (lines 243–245).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L243-L245

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt

theorem LangtonsAnt.Stacked.left : ∀ {Bs Cs : List Layer}, Stacked (Bs ++ Cs) → Stacked Bs := by sorry
