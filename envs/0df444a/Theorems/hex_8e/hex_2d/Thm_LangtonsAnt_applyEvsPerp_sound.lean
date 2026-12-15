-- Prove2me | Theorems.hex_8e.hex_2d.Thm_LangtonsAnt_applyEvsPerp_sound
-- name    : LangtonsAnt.applyEvsPerp_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:36.331288+00:00
-- url     : https://prove2.me/theorems/8e2d2643-de8e-52ae-8549-e158140dcf98
-- title:
--   Soundness of block-event interpretation for two perpendicular stretches
-- statement:
--   Let $d_1, d_2 : \mathrm{Drift}$, let $b : \mathrm{Block}$ satisfy `b.Ok τ`, let $\sigma$ be an initial state with initial seams $s_1, s_2 \in \mathbb{Z}$, let $\mathrm{evs} : \mathrm{List}\;\mathrm{Ev}$, and let $a, b_0, a', b' \in \mathbb{Z}$. If `applyEvsPerp d1 d2 b evs a bb = some (a', b')` and there exist crossing counts $m_1, m_2 \in \mathbb{N}$ such that `GuardedPerp d1.lvl d2.lvl P σ s₁ s₂ τ a bb m₁ m₂` holds, then there exist $m_1', m_2' \in \mathbb{N}$ such that `GuardedPerp d1.lvl d2.lvl P σ s₁ s₂ τ a' b' m₁' m₂'` holds.
--
--   This certifies that executing a block's seam and crossing events preserves perpendicular two-stretch guard validity.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.applyEvsPerp_sound` in `LangtonsAnt.Checker` (lines 841–895).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L841-L895

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.applyEvsPerp_sound {d1 d2 : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {σ : State} {s₁ s₂ : Int} :
    ∀ (evs : List Ev) (a bb a' b' : Int), applyEvsPerp d1 d2 b evs a bb = some (a', b') →
      (∃ m₁ m₂, GuardedPerp d1.lvl d2.lvl P σ s₁ s₂ τ a bb m₁ m₂) →
      ∃ m₁ m₂, GuardedPerp d1.lvl d2.lvl P σ s₁ s₂ τ a' b' m₁ m₂ := by sorry
