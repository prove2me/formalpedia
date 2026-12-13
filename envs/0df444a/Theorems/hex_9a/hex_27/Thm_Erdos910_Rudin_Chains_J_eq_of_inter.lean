-- Prove2me | Theorems.hex_9a.hex_27.Thm_Erdos910_Rudin_Chains_J_eq_of_inter
-- name    : Erdos910.Rudin.Chains.J_eq_of_inter
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:45.60914+00:00
-- url     : https://prove2.me/theorems/9a2780e9-5e46-5bcb-9689-e91aeb8b5e54
-- title:
--   Distinct pieces cover disjoint heights
-- statement:
--   The *chart* of a block of links $[a, b]$ of stage $s$ describes how stage $s + d$ passes over $[a, b]$: as finitely many *pieces* (`pieces`), each a block of links $[c, e]$ of stage $s + d$ with an affine map $(x, y) \mapsto (\alpha + \sigma x / P,\ \beta + \sigma y / P)$, $\sigma = \pm 1$, into the coordinates of stage $s$ (`Piece`, `hor`, `hgt`). The set of heights a piece covers is $J$. Let $[a, b]$ be a block of links inside a run of stage $s$. If two pieces $pc, pc'$ at the same depth have $J(pc) \cap J(pc') \ne \emptyset$, then $pc = pc'$.
--
--   _Role:_ the disjointness half of the chart lemma.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/DisjointStrips.lean#L40-L71

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] {S₀ : Stage E}

theorem Erdos910.Rudin.Chains.J_eq_of_inter {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) :
    ∀ d, ∀ pc ∈ pieces S₀ s a b d, ∀ pc' ∈ pieces S₀ s a b d,
      (pc.J ∩ pc'.J).Nonempty → pc = pc' := by sorry
