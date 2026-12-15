-- Prove2me | Theorems.hex_6e.hex_a8.Thm_LangtonsAnt_Agree_run
-- name    : LangtonsAnt.Agree.run
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:34.896317+00:00
-- url     : https://prove2.me/theorems/6ea8bfac-1059-59b3-ba26-22a33425d228
-- title:
--   Persistence of regional state agreement along runs
-- statement:
--   Let $R \subseteq \mathbb{Z}^2$ (`Cell → Prop`) be a lattice region, $n \in \mathbb{N}$ a step count, and $s, t : \mathrm{State}$ two states satisfying $\mathrm{Agree}(R, s, t)$—meaning $s.\mathrm{pos} = t.\mathrm{pos}$, $s.\mathrm{dir} = t.\mathrm{dir}$, and $s.\mathrm{col}(z) = t.\mathrm{col}(z)$ for every $z \in R$. Suppose the first ant stays inside $R$ before every step:
--
--   $$\forall j < n, \quad (\mathrm{run}(j, s)).\mathrm{pos} \in R.$$
--
--   Then the two states still agree on $R$ after $n$ steps, i.e., $\mathrm{Agree}(R, \mathrm{run}(n, s), \mathrm{run}(n, t))$. This locality theorem formalizes that an ant's trajectory depends only on cell colors within the region it visits.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.HighwayLemma` (lines 87–97).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/HighwayLemma.lean#L87-L97

import Definitions.hex_65.hex_d3.Def_LangtonsAnt_HighwayLemma
open LangtonsAnt

theorem LangtonsAnt.Agree.run {R : Cell → Prop} (n : Nat) {s t : State} (h : Agree R s t)
    (hp : ∀ j, j < n → R (run j s).pos) : Agree R (run n s) (run n t) := by sorry
