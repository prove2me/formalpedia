-- Prove2me | Theorems.hex_60.hex_ac.Thm_LangtonsAnt_listFrom_sound
-- name    : LangtonsAnt.listFrom_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:09.67705+00:00
-- url     : https://prove2.me/theorems/60acdbe2-ee80-5d7d-a611-5890237360dd
-- title:
--   Soundness of timed visited-cell enumeration for multi-stretch families
-- statement:
--   Let $\mathrm{ds} : \mathrm{List}\; (\mathrm{SDrift} \times \mathbb{Z})$, $\mathrm{cells} : \mathrm{List}\; \mathrm{Cell}$, $w : \mathrm{Drift}$, $\mathrm{final}, B_0 \in \mathbb{N}$, $\mathrm{evs} : \mathrm{List}\; (\mathbb{N} \times \mathrm{EvQ})$, $\mathrm{ids}, \mathrm{ids}' : \mathrm{List}\; (\mathbb{N} \times \mathbb{N})$, and $L : \mathrm{List}\; \mathrm{Entry}$, and assume `listFrom ds cells w final evs B₀ = some (ids, L, ids')`. Then for every assignment of stretch counts $\nu : \mathbb{N} \to \mathbb{N}$, letting $M_\nu = \mathrm{memberL}\; \nu\; (\mathrm{specs0}\; 0\; \mathrm{ds})\; \mathrm{cells}$ and $P = 104$:
--
--   1. $\mathrm{ReachesHighway}\; w\; M_\nu$,
--   2. $\forall t \ge P \cdot B_0 + \mathrm{ins}\; \nu\; \mathrm{ids},\quad \mathrm{Listed}\; \nu\; L\; (\mathrm{run}\; t\; M_\nu).\mathrm{pos}$, and
--   3. $\forall j \in \mathbb{N},\quad (\mathrm{run}\; (P \cdot \mathrm{final} + \mathrm{ins}\; \nu\; \mathrm{ids} + \mathrm{ins}\; \nu\; \mathrm{ids}' + j + P)\; M_\nu).\mathrm{pos} = (\mathrm{run}\; (P \cdot \mathrm{final} + \mathrm{ins}\; \nu\; \mathrm{ids} + \mathrm{ins}\; \nu\; \mathrm{ids}' + j)\; M_\nu).\mathrm{pos} + w.\mathrm{vec}$.
--
--   This is the multi-stretch generalization of visit-list enumeration, simultaneously certifying highway entry, exact onset time, and complete visited-cell coverage from block $B_0$ onward for arbitrary-length crossings and scaled drifts.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.listFrom_sound` in module `LangtonsAnt.ListsMany` (lines 709–785).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ListsMany.lean#L709-L785

import Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany
open LangtonsAnt

theorem LangtonsAnt.listFrom_sound {ds : List (SDrift × Int)} {cells : List Cell} {w : Drift} {final : Nat}
    {evs : List (Nat × EvQ)} {B₀ : Nat} {ids : List (Nat × Nat)} {L : List Entry} {ids' : List (Nat × Nat)}
    (h : listFrom ds cells w final evs B₀ = some (ids, L, ids')) (ν : Nat → Nat) :
    ReachesHighway w (memberL ν (specs0 0 ds) cells) ∧
    (∀ t, P * B₀ + ins ν ids ≤ t → Listed ν L (run t (memberL ν (specs0 0 ds) cells)).pos) ∧
    ∀ j, (run (P * final + ins ν ids + ins ν ids' + j + P) (memberL ν (specs0 0 ds) cells)).pos
      = (run (P * final + ins ν ids + ins ν ids' + j) (memberL ν (specs0 0 ds) cells)).pos + w.vec := by sorry
