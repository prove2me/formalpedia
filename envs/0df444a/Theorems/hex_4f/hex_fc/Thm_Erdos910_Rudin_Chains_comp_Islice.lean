-- Prove2me | Theorems.hex_4f.hex_fc.Thm_Erdos910_Rudin_Chains_comp_Islice
-- name    : Erdos910.Rudin.Chains.comp_Islice
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:05.460467+00:00
-- url     : https://prove2.me/theorems/4ffc52ac-48eb-570d-b627-ae3981e39140
-- title:
--   The composite step maps carry I onto I
-- statement:
--   For all $s, d$, the composite of the step maps from stage $s + d$ down to stage $s$ (`comp`) maps $I$ in the coordinates of stage $s + d$ onto $I$ in the coordinates of stage $s$ (`Islice`):
--   $$\mathrm{comp}_{s,d}\big(I_{s+d}\big) = I_s.$$
--
--   _Role:_ compatibility of the coordinate descriptions of $I$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Chart.lean#L120-L132

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem Erdos910.Rudin.Chains.comp_Islice (s d : ℕ) : comp S₀ s d '' Islice S₀ (s + d) = Islice S₀ s := by sorry
