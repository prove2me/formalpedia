-- Prove2me | Theorems.hex_9b.hex_6d.Thm_LangtonsAnt_GuardedT_blockT
-- name    : LangtonsAnt.GuardedT.blockT
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:52.649492+00:00
-- url     : https://prove2.me/theorems/9b6d8435-b4f2-51ee-b98d-43a026ef154b
-- title:
--   Single-block advancement of a timed single-corridor guard
-- statement:
--   Let $d$ be a highway drift with leveling $d.\mathrm{lvl}$ and period $P = 104$, let $b$ be a block satisfying `b.Ok τ` for a state $\tau$, and let $n \in \mathbb{N}$, $\sigma$ be an initial state, $s_0, s, s' \in \mathbb{Z}$, $k, m, x \in \mathbb{N}$, $V : \mathrm{Cell} \to \mathrm{Prop}$, and $\mathrm{evs}$ be a list of guard events. Suppose that:
--
--   1. $\mathrm{GuardedT}\; d.\mathrm{lvl}\; P\; n\; \sigma\; s_0\; k\; \tau\; s\; m\; V$ holds (a timed guard connects $(\sigma, s_0)$ to $(\tau, s)$ in $k$ base steps with $m$ crossings and visited-cell predicate $V$ for the $n$-stretched run),
--   2. `applyEvsT d b evs s = some (s', x)` (applying the block events $\mathrm{evs}$ to $b$ from seam $s$ succeeds with updated seam $s'$ and $x$ crossings), and
--   3. `clearChk d b.ps b.c'.pos s' = true` (the executable clearance check certifies that the ant stays clear of seam $s'$ throughout the $P$-step block).
--
--   Then the timed guard advances across the $P$-step block to `run P τ` with seam $s'$ and $m + x$ crossings:
--
--   $$\mathrm{GuardedT}\; d.\mathrm{lvl}\; P\; n\; \sigma\; s_0\; (k + P)\; (\mathrm{run}\; P\; \tau)\; s'\; (m + x)\; V',$$
--
--   where $V'(z)$ holds whenever $V(z)$ holds, or $x > 0$ and $z$ belongs to `CrossCells d n τ` (cells $( \mathrm{run}\; i\; \tau ).\mathrm{pos} + j \cdot d.\mathrm{vec}$ with $i < P$ and $j \le n$), or there exists $i < P$ with $z = \mathrm{mv}(\mathrm{decide}(s' \le d.\mathrm{lev}(\tau.\mathrm{pos})), n, d, (\mathrm{run}\; i\; \tau).\mathrm{pos})$.
--
--   This theorem encapsulates one checked $104$-step block transition for executable timed-guard loops that simultaneously track crossing counts and visited cells.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.GuardedT.blockT` in module `LangtonsAnt.CoverLists` (lines 227–248).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverLists.lean#L227-L248

import Definitions.hex_c4.hex_f6.Def_LangtonsAnt_CoverLists
open LangtonsAnt

theorem LangtonsAnt.GuardedT.blockT {d : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {n : Nat} {σ : State}
    {s₀ : Int} {k : Nat} {s : Int} {m : Nat} {V : Cell → Prop} {evs : List Ev} {s' : Int} {x : Nat}
    (hg : GuardedT d.lvl P n σ s₀ k τ s m V) (he : applyEvsT d b evs s = some (s', x))
    (hc : clearChk d b.ps b.c'.pos s' = true) :
    GuardedT d.lvl P n σ s₀ (k + P) (run P τ) s' (m + x)
      (fun z => (V z ∨ (0 < x ∧ CrossCells d n τ z)) ∨
        ∃ i, i < P ∧ z = mv (decide (s' ≤ d.lev τ.pos)) n d (run i τ).pos) := by sorry
