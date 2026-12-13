-- Prove2me | Theorems.hex_92.hex_d5.Thm_Erdos910_Rudin_Chain_inter_link_nonempty
-- name    : Erdos910.Rudin.Chain.inter_link_nonempty
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:34.793345+00:00
-- url     : https://prove2.me/theorems/92d56606-1ff0-56b6-ba9b-65059ae40389
-- title:
--   Connected sets cannot skip links of a chain
-- statement:
--   Let $\Gamma$ be a chain of 2-cells and $C \subseteq \Gamma^*$ preconnected. If $C$ meets the links $L_i$ and $L_j$ with $i \le k \le j$, then $C$ meets $L_k$.
--
--   A chain $\Gamma$ of 2-cells (`Chain`, Rudin 1.1) is a finite sequence of links $L_0, \dots, L_{n-1}$ in which consecutive links meet in an arc and non-consecutive links are disjoint; $\Gamma^*$ is the union of the links.
--
--   _Role:_ the basic chain argument behind indecomposability.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Indec.lean#L98-L130

import Mathlib
import Definitions.hex_1c.hex_df.Def_Rudin_Continuum_Indec

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]
open Erdos910.Rudin.Chain
variable (Γ : Chain E)

theorem Erdos910.Rudin.Chain.inter_link_nonempty {C : Set E} (hC : IsPreconnected C) (hCs : C ⊆ Γ.star) {i j k : ℕ}
    (hj : j < Γ.len) (hik : i ≤ k) (hkj : k ≤ j) (hi' : (C ∩ Γ.link i).Nonempty)
    (hj' : (C ∩ Γ.link j).Nonempty) : (C ∩ Γ.link k).Nonempty := by sorry
