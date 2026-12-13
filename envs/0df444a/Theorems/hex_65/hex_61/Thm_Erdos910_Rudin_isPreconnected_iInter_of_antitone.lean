-- Prove2me | Theorems.hex_65.hex_61.Thm_Erdos910_Rudin_isPreconnected_iInter_of_antitone
-- name    : Erdos910.Rudin.isPreconnected_iInter_of_antitone
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:21.830924+00:00
-- url     : https://prove2.me/theorems/65619e2b-e964-5a5d-9da5-f96163f88a13
-- title:
--   Nested compact connected sets
-- statement:
--   If $K_0 \supseteq K_1 \supseteq \cdots$ are compact preconnected sets, then
--   $$\bigcap_n K_n \text{ is preconnected.}$$
--
--   _Role:_ used to show that $I = \bigcap_n \Gamma_n^*$ is a continuum.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Indec.lean#L23-L54

import Mathlib
import Definitions.hex_1c.hex_df.Def_Rudin_Continuum_Indec

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]

theorem Erdos910.Rudin.isPreconnected_iInter_of_antitone {K : ℕ → Set E} (hK : Antitone K)
    (hc : ∀ n, IsCompact (K n)) (hp : ∀ n, IsPreconnected (K n)) : IsPreconnected (⋂ n, K n) := by sorry
