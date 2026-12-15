-- Prove2me | Theorems.hex_8f.hex_41.Thm_LangtonsAnt_checkL_sound
-- name    : LangtonsAnt.checkL_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:08.912669+00:00
-- url     : https://prove2.me/theorems/8f41c517-6833-5ceb-b8ef-c2cfe5ae6490
-- title:
--   Soundness of the multi-stretch guard checker `checkL`
-- statement:
--   Let $\mathrm{ds} : \mathrm{List}\; (\mathrm{SDrift} \times \mathbb{Z})$ be a list of initial stretches (each given by a scaled drift and fill-interval lower bound $\mathrm{lo}$, forming initial seam $\mathrm{lo} + 4$), $\mathrm{cells} : \mathrm{List}\; \mathrm{Cell}$ be the base black cells, $w : \mathrm{Drift}$ be the final highway drift, $\mathrm{final} \in \mathbb{N}$ be the certificate block index, and $\mathrm{evs} : \mathrm{List}\; (\mathbb{N} \times \mathrm{Ev})$ be the indexed guard rules. If `checkL ds cells w final evs = true`, then for every assignment of stretch counts $\nu : \mathbb{N} \to \mathbb{N}$ the corresponding family member reaches the highway with drift $w$:
--
--   $$\mathrm{checkL}\; \mathrm{ds}\; \mathrm{cells}\; w\; \mathrm{final}\; \mathrm{evs} = \mathrm{true} \implies \forall \nu : \mathbb{N} \to \mathbb{N},\; \mathrm{ReachesHighway}\; w\; \bigl(\mathrm{memberL}\; \nu\; (\mathrm{specs0}\; 0\; \mathrm{ds})\; \mathrm{cells}\bigr).$$
--
--   This is the main soundness theorem for untimed (`CERT`) multi-stretch lines with arbitrary numbers of parallel, perpendicular, opposite, and multi-period stretches.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.checkL_sound` in module `LangtonsAnt.CheckerMany` (lines 578–592).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CheckerMany.lean#L578-L592

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany
open LangtonsAnt

theorem LangtonsAnt.checkL_sound {ds : List (SDrift × Int)} {cells : List Cell} {w : Drift} {final : Nat}
    {evs : List (Nat × Ev)} (h : checkL ds cells w final evs = true) (ν : Nat → Nat) :
    ReachesHighway w (memberL ν (specs0 0 ds) cells) := by sorry
