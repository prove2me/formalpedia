-- Prove2me | Theorems.hex_b4.hex_5b.Thm_LangtonsAnt_abs_bstep
-- name    : LangtonsAnt.abs_bstep
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:38.414788+00:00
-- url     : https://prove2.me/theorems/b45bf72a-df90-5744-a9d4-698095ca8f1a
-- title:
--   Single-step simulation soundness of the bitmask ant model
-- statement:
--   Let $b : \mathrm{BState}$ be a state of the bitmask-backed computable model (grid bitmask $b.\mathrm{grid} \in \mathbb{N}$, ant key $b.\mathrm{key} \in \mathbb{N}$, and heading $b.\mathrm{dir} : \mathrm{Dir}$) whose ant key satisfies $\mathrm{Interior}(b.\mathrm{key})$, i.e., $8 \le b.\mathrm{key} \bmod 128 \le 119$ and $1024 \le b.\mathrm{key}$. Writing $b.\mathrm{abs} : \mathrm{State}$ for the corresponding lattice state (black inside the window $\mathrm{InWin}$ precisely where the bit at $\mathrm{keyOf}(z)$ is set, positioned at $\mathrm{cellOf}(b.\mathrm{key})$ with heading $b.\mathrm{dir}$), one computable transition simulates one lattice transition:
--
--   $$(\mathrm{bstep}(b)).\mathrm{abs} = \mathrm{step}(b.\mathrm{abs}).$$
--
--   This simulation lemma is the foundation linking fast kernel bitmask arithmetic to the abstract definition of Langton's ant.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Bitmask` (lines 104–128).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Bitmask.lean#L104-L128

import Definitions.hex_b5.hex_fe.Def_LangtonsAnt_Bitmask
open LangtonsAnt

theorem LangtonsAnt.abs_bstep (b : BState) (h : Interior b.key) : (bstep b).abs = step b.abs := by sorry
