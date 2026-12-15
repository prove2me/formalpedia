-- Prove2me | Theorems.hex_7a.hex_5a.Thm_LangtonsAnt_brun_sound
-- name    : LangtonsAnt.brun_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:37.887912+00:00
-- url     : https://prove2.me/theorems/7a5a575b-b361-5d66-90fc-2ed87f2a591a
-- title:
--   Soundness of multi-step bitmask simulation runs
-- statement:
--   For any step count $n \in \mathbb{N}$ and computable states $b, b' : \mathrm{BState}$, suppose the checked bitmask runner succeeds with $\mathrm{brun}(n, b) = \mathrm{some}\; b'$ (verifying $\mathrm{Interior}$ before each step) and the initial grid is clean ($\mathrm{Clean}(b.\mathrm{grid})$, meaning every set bit $i$ satisfies $\mathrm{Interior}(i)$). Then the abstracted trajectory reaches $b'.\mathrm{abs}$ in $n$ steps and preserves cleanliness:
--
--   $$\mathrm{run}(n, b.\mathrm{abs}) = b'.\mathrm{abs} \;\land\; \mathrm{Clean}(b'.\mathrm{grid}).$$
--
--   This lifts one-step bitmask simulation to arbitrary finite kernel-evaluated runs.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Bitmask` (lines 155–172).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Bitmask.lean#L155-L172

import Definitions.hex_b5.hex_fe.Def_LangtonsAnt_Bitmask
open LangtonsAnt

theorem LangtonsAnt.brun_sound : ∀ (n : Nat) (b b' : BState), brun n b = some b' → Clean b.grid →
    run n b.abs = b'.abs ∧ Clean b'.grid := by sorry
