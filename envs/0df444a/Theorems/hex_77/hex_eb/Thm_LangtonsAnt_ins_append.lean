-- Prove2me | Theorems.hex_77.hex_eb.Thm_LangtonsAnt_ins_append
-- name    : LangtonsAnt.ins_append
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:09.601963+00:00
-- url     : https://prove2.me/theorems/77ebc428-db09-5899-b899-35ecfbb73005
-- title:
--   Additivity of inserted crossing steps over list concatenation
-- statement:
--   For every assignment of stretch counts $\nu : \mathbb{N} \to \mathbb{N}$ and all lists $a, b : \mathrm{List}\; (\mathbb{N} \times \mathbb{N})$ of crossing records `(id, q)`:
--
--   $$\mathrm{ins}\; \nu\; (a \mathbin{+\!\!+} b) = \mathrm{ins}\; \nu\; a + \mathrm{ins}\; \nu\; b,$$
--
--   where `ins ν l` sums $q \cdot \nu(i)$ over all pairs $(i, q)$ in $l$.
--
--   This additive law lets multi-block loops and rule lists accumulate inserted crossing steps modularly.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.ins_append` in module `LangtonsAnt.ListsMany` (lines 339–346).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ListsMany.lean#L339-L346

import Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany
open LangtonsAnt

theorem LangtonsAnt.ins_append (ν : Nat → Nat) : ∀ (a b : List (Nat × Nat)), ins ν (a ++ b) = ins ν a + ins ν b := by sorry
