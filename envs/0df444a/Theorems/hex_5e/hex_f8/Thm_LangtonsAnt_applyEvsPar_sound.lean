-- Prove2me | Theorems.hex_5e.hex_f8.Thm_LangtonsAnt_applyEvsPar_sound
-- name    : LangtonsAnt.applyEvsPar_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:36.448913+00:00
-- url     : https://prove2.me/theorems/5ef85607-4358-53ba-b525-9f7d7c3a2037
-- title:
--   Soundness of block-event interpretation for two parallel stretches
-- statement:
--   Let $d : \mathrm{Drift}$, let $b : \mathrm{Block}$ satisfy `b.Ok τ`, let $\sigma$ be an initial state with initial seams $s_1, s_2 \in \mathbb{Z}$, let $\mathrm{evs} : \mathrm{List}\;\mathrm{Ev}$, and let $a, b_0, a', b' \in \mathbb{Z}$. If `applyEvsPar d b evs a bb = some (a', b')` and there exist $m_1, m_2 \in \mathbb{N}$ such that `GuardedPar d.lvl P σ s₁ s₂ τ a bb m₁ m₂` holds, then there exist $m_1', m_2' \in \mathbb{N}$ such that `GuardedPar d.lvl P σ s₁ s₂ τ a' b' m₁' m₂'` holds.
--
--   This certifies that executing a block's seam and crossing events preserves parallel two-stretch guard validity and seam ordering.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.applyEvsPar_sound` in `LangtonsAnt.Checker` (lines 911–967).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Checker.lean#L911-L967

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
open LangtonsAnt

theorem LangtonsAnt.applyEvsPar_sound {d : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {σ : State} {s₁ s₂ : Int} :
    ∀ (evs : List Ev) (a bb a' b' : Int), applyEvsPar d b evs a bb = some (a', b') →
      (∃ m₁ m₂, GuardedPar d.lvl P σ s₁ s₂ τ a bb m₁ m₂) →
      ∃ m₁ m₂, GuardedPar d.lvl P σ s₁ s₂ τ a' b' m₁ m₂ := by sorry
