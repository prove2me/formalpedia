-- Prove2me | Theorems.hex_7a.hex_6e.Thm_LangtonsAnt_GuardedT_steps_low
-- name    : LangtonsAnt.GuardedT.steps_low
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:22.42074+00:00
-- url     : https://prove2.me/theorems/7a6e3fe3-1e6c-5646-90f9-068b51a65a1c
-- title:
--   Extending a timed guard across $j$ steps below the seam buffer
-- statement:
--   Let $L$ be a leveling, $P, n, k, m, j \in \mathbb{N}$, $\sigma, \tau$ be states, $s_0, s \in \mathbb{Z}$, and $V : \mathrm{Cell} \to \mathrm{Prop}$. Given a timed guard `GuardedT L P n σ s₀ k τ s m V` such that $L.\mathrm{lev}((\mathrm{run}_i(\tau)).\mathrm{pos}) < s - 4$ for every $i \le j$, the guard extends across all $j$ steps without crossing:
--
--   $$\mathrm{GuardedT}\; L\; P\; n\; \sigma\; s_0\; (k + j)\; (\mathrm{run}_j(\tau))\; s\; m\; \left(\lambda z.\; V(z) \lor \exists i < j,\; z = (\mathrm{run}_i(\tau)).\mathrm{pos}\right).$$
--
--   This packages an entire low-side trajectory segment (such as a full period-$P$ block) into one timed guard step.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.GuardedT.steps_low` in `LangtonsAnt.Timed` (lines 170–188).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Timed.lean#L170-L188

import Definitions.hex_dd.hex_db.Def_LangtonsAnt_Timed
open LangtonsAnt

theorem LangtonsAnt.GuardedT.steps_low {L : Leveling} {P n : Nat} {σ : State} {s₀ : Int} {k : Nat} {τ : State}
    {s : Int} {m : Nat} {V : Cell → Prop} (hg : GuardedT L P n σ s₀ k τ s m V) :
    ∀ (j : Nat), (∀ i, i ≤ j → L.lev (run i τ).pos < s - 4) →
      GuardedT L P n σ s₀ (k + j) (run j τ) s m (fun z => V z ∨ ∃ i, i < j ∧ z = (run i τ).pos) := by sorry
