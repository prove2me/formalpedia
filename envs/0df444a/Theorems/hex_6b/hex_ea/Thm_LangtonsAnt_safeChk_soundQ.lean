-- Prove2me | Theorems.hex_6b.hex_ea.Thm_LangtonsAnt_safeChk_soundQ
-- name    : LangtonsAnt.safeChk_soundQ
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:08.231211+00:00
-- url     : https://prove2.me/theorems/6bea5a17-a9bf-56bf-8c06-b67d63c40b07
-- title:
--   Soundness of the safety check for $q$-step blocks
-- statement:
--   Let $q \in \mathbb{N}$, $b : \mathrm{Block}$, and $\tau : \mathrm{State}$ satisfy `hb : b.OkQ q τ` (section variables in scope), and let $d : \mathrm{SDrift}$ and $s \in \mathbb{Z}$. If `safeChk d b.ps b.c'.pos s = true`, then `Safe d.lvl s q τ` holds:
--
--   $$\bigl((\forall i < q,\; d.\mathrm{lvl}.\mathrm{lev}((\mathrm{run}\; i\; \tau).\mathrm{pos}) < s - 4) \land d.\mathrm{lvl}.\mathrm{lev}((\mathrm{run}\; q\; \tau).\mathrm{pos}) < s\bigr) \lor \bigl(\forall i \le q,\; s \le d.\mathrm{lvl}.\mathrm{lev}((\mathrm{run}\; i\; \tau).\mathrm{pos})\bigr).$$
--
--   This verifies the inner-layer safety obligation needed for a $q$-step crossing block to commute with inner stretches.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.safeChk_soundQ` in module `LangtonsAnt.CheckerMany` (lines 149–163).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CheckerMany.lean#L149-L163

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany
open LangtonsAnt
variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ)
include hb

theorem LangtonsAnt.safeChk_soundQ {d : SDrift} {s : Int} (h : safeChk d b.ps b.c'.pos s = true) : Safe d.lvl s q τ := by sorry
