-- Prove2me | Theorems.hex_49.hex_72.Thm_Erdos910_Rudin_closure_eq_of_countable_inter_composant
-- name    : Erdos910.Rudin.closure_eq_of_countable_inter_composant
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:09.937372+00:00
-- url     : https://prove2.me/theorems/4972701a-8e1d-5042-ac89-e170b7786f63
-- title:
--   Sets meeting composants countably have dense connected subsets
-- statement:
--   Let $K$ be a continuum and $M \subseteq K$ such that $M$ meets each composant of $K$ in a countable set. Then every preconnected $N \subseteq M$ with at least two points is dense in $K$:
--   $$\overline N = K.$$
--   The composant of $p$ in $K$ is the union of all proper subcontinua of $K$ containing $p$ (`composant`).
--
--   _Role:_ density, so that separators can be used to test connectedness inside $M$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continua.lean#L123-L135

import Mathlib
import Definitions.hex_89.hex_0a.Def_Rudin_Continua

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [MetricSpace E]
variable {K : Set E} {p q : E}

theorem Erdos910.Rudin.closure_eq_of_countable_inter_composant (hK : IsContinuum K) {M N : Set E}
    (hMK : M ⊆ K) (hcount : ∀ p, (M ∩ composant K p).Countable) (hNM : N ⊆ M)
    (hN : IsPreconnected N) (hNt : N.Nontrivial) : closure N = K := by sorry
