-- Prove2me | Theorems.hex_97.hex_52.Thm_LangtonsAnt_exists_of_mem_posList
-- name    : LangtonsAnt.exists_of_mem_posList
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:36.734337+00:00
-- url     : https://prove2.me/theorems/975292a4-5e3e-5f27-aef1-42ba9b6c2568
-- title:
--   Extraction of a visit timestamp from membership in the position list
-- statement:
--   For every $n \in \mathbb{N}$, state $\sigma$, and cell $z \in \mathbb{Z}^2$, if $z \in \mathrm{posList}_n(\sigma)$, then there exists an index $j < n$ such that $(\mathrm{run}_j(\sigma)).\mathrm{pos} = z$:
--
--   $$z \in \mathrm{posList}_n(\sigma) \implies \exists j < n,\; (\mathrm{run}_j(\sigma)).\mathrm{pos} = z.$$
--
--   This converse of `mem_posList` certifies that every cell enumerated by a recorded position trace is genuinely visited before step $n$.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.exists_of_mem_posList` in `LangtonsAnt.CoverFamilies` (lines 27–35).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverFamilies.lean#L27-L35

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
open LangtonsAnt

theorem LangtonsAnt.exists_of_mem_posList :
    ∀ (n : Nat) (σ : State) (z : Cell), z ∈ posList n σ → ∃ j, j < n ∧ (run j σ).pos = z := by sorry
