-- Prove2me | Theorems.hex_b2.hex_d0.Thm_LangtonsAnt_loopV_sound
-- name    : LangtonsAnt.loopV_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:52.691739+00:00
-- url     : https://prove2.me/theorems/b2d04e57-707b-56af-b226-5dff80a66972
-- title:
--   Soundness of the single-corridor visit-list loop
-- statement:
--   Let $d, w$ be highway drifts, $\mathrm{final} \in \mathbb{N}$, $\tau_0$ a state, and $s_0 \in \mathbb{Z}$. For all $\mathrm{fuel}, B \in \mathbb{N}$, computable state $c$, seam $s \in \mathbb{Z}$, indexed event list $\mathrm{evs}$, accumulated cell lists $\mathrm{lo}, \mathrm{hi}, \mathrm{cs}$, output state $c_F$, side flag $f \in \mathrm{Bool}$, and output cell lists $\mathrm{lo}', \mathrm{hi}', \mathrm{cs}'$, suppose:
--
--   1. `loopV d w final fuel B c s evs lo hi cs = some (cF, f, lo', hi', cs')`, and
--   2. for every $n \in \mathbb{N}$ there exist $k, m \in \mathbb{N}$ such that $\mathrm{GuardedT}\; d.\mathrm{lvl}\; P\; n\; \tau_0\; s_0\; k\; c.\mathrm{abs}\; s\; m\; (\mathrm{DenV}\; d\; n\; \mathrm{lo}\; \mathrm{hi}\; \mathrm{cs})$.
--
--   Then there exist a seam $s' \in \mathbb{Z}$ and a region $R : \mathrm{Cell} \to \mathrm{Prop}$ such that:
--
--   $$\mathrm{HighwayCert}\; P\; w.\mathrm{vec}\; R\; c_F.\mathrm{abs} \;\land\; \bigl((f = \mathrm{true} \land \forall z,\, R(z) \implies s' \le d.\mathrm{lvl}.\mathrm{lev}(z)) \lor (f = \mathrm{false} \land \forall z,\, R(z) \implies d.\mathrm{lvl}.\mathrm{lev}(z) < s')\bigr)$$
--
--   and for every $n \in \mathbb{N}$ there exist $k, m \in \mathbb{N}$ such that $\mathrm{GuardedT}\; d.\mathrm{lvl}\; P\; n\; \tau_0\; s_0\; k\; c_F.\mathrm{abs}\; s'\; m\; (\mathrm{DenV}\; d\; n\; \mathrm{lo}'\; \mathrm{hi}'\; \mathrm{cs}')$, where $\mathrm{DenV}$ denotes the union of $\mathrm{lo}'$, $\mathrm{hi}' + n \cdot d.\mathrm{vec}$, and $\mathrm{cs}' + j \cdot d.\mathrm{vec}$ ($0 \le j \le n$).
--
--   This soundness theorem guarantees that the block-by-block visit-list enumerator `loopV` terminates at a one-sided highway certificate while soundly over-approximating all cells visited across all family members $n$.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.loopV_sound` in module `LangtonsAnt.CoverLists` (lines 349–474).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverLists.lean#L349-L474

import Definitions.hex_c4.hex_f6.Def_LangtonsAnt_CoverLists
open LangtonsAnt

theorem LangtonsAnt.loopV_sound {d w : Drift} {final : Nat} {τ₀ : State} {s₀ : Int} :
    ∀ (fuel B : Nat) (c : CSt) (s : Int) (evs : List (Nat × Ev)) (lo hi cs : List Cell)
      (cF : CSt) (f : Bool) (lo' hi' cs' : List Cell),
      loopV d w final fuel B c s evs lo hi cs = some (cF, f, lo', hi', cs') →
      (∀ n, ∃ k m, GuardedT d.lvl P n τ₀ s₀ k c.abs s m (DenV d n lo hi cs)) →
      ∃ (s' : Int) (R : Cell → Prop), HighwayCert P w.vec R cF.abs ∧
        ((f = true ∧ ∀ z, R z → s' ≤ d.lvl.lev z) ∨ (f = false ∧ ∀ z, R z → d.lvl.lev z < s')) ∧
        ∀ n, ∃ k m, GuardedT d.lvl P n τ₀ s₀ k cF.abs s' m (DenV d n lo' hi' cs') := by sorry
