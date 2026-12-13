-- Prove2me | Theorems.hex_a0.hex_10.Thm_Erdos910_Rudin_Chains_Stage_not_isPreconnected_diff_cut
-- name    : Erdos910.Rudin.Chains.Stage.not_isPreconnected_diff_cut
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:36.251334+00:00
-- url     : https://prove2.me/theorems/a010df6d-cb8e-5645-8a2c-a8c17504e947
-- title:
--   A vertical cut disconnects a stage
-- statement:
--   Let $S$ be a stage (a chain given as $\varphi([0, L] \times [0, 1])$, `Stage`), $K \subseteq \varphi([0, L] \times [0,1])$, and $1 < x_0 < L - 1$. If $K$ has a point in the first link and a point in the last link, then removing the cut $\varphi(\{x_0\} \times [0,1])$ (`cut`) disconnects $K$:
--   $$K \setminus \big(K \cap \varphi(\{x_0\} \times [0,1])\big) \text{ is not preconnected.}$$
--
--   _Role:_ produces separators of $I$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Separation.lean#L44-L97

import Mathlib
import Definitions.hex_d7.hex_02.Def_Rudin_Continuum_Separation

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E]

theorem Erdos910.Rudin.Chains.Stage.not_isPreconnected_diff_cut (S : Stage E) {K : Set E}
    (hK : K ⊆ S.φ '' rect S.L) {x₀ : ℝ} (h1 : 1 < x₀) (h2 : x₀ + 1 < S.L) {p q : E}
    (hp : p ∈ K) (hp0 : p ∈ S.φ '' slink 0) (hq : q ∈ K) (hq1 : q ∈ S.φ '' slink (S.L - 1)) :
    ¬ IsPreconnected (K \ (K ∩ S.cut x₀)) := by sorry
