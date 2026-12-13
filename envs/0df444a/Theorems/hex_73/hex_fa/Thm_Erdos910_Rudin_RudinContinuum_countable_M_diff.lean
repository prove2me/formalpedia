-- Prove2me | Theorems.hex_73.hex_fa.Thm_Erdos910_Rudin_RudinContinuum_countable_M_diff
-- name    : Erdos910.Rudin.RudinContinuum.countable_M_diff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:30.889308+00:00
-- url     : https://prove2.me/theorems/73fa7ef5-9684-5f6e-b5b0-25ea7041ec3e
-- title:
--   Rudin's set has only countable complements of connected subsets
-- statement:
--   $R$ is a `RudinContinuum`: the abstract interface that §3–4 of Rudin's paper use about the continuum of §1–2 (an indecomposable continuum $I$ with its sections, strips, families $G(S)$, special points, and Lemmas 1–4). Let the space be separable, let $g$ enumerate every target before $\omega_1$, and let $M = \bigcup_{\alpha < \omega_1} A_\alpha$ (`M`). If $N \subseteq M$ is connected with at least two points, then
--   $$M \setminus N \text{ is countable.}$$
--
--   _Role:_ §4 of Rudin's paper, the main property of $M$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Construction.lean#L267-L323

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction

open Set Metric Topology Cardinal Ordinal Order
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.RudinContinuum
variable {E : Type} [MetricSpace E] (R : RudinContinuum E)
variable {R}
variable (R)
variable {R} (g : Ordinal.{0} → R.Tgt)
variable (R)
variable {R}
variable {g}

theorem Erdos910.Rudin.RudinContinuum.countable_M_diff [TopologicalSpace.SeparableSpace E]
    (hg : ∀ t, ∃ α < ω₁, g α = t) {N : Set E} (hNM : N ⊆ R.M g) (hN : IsConnected N)
    (hNt : N.Nontrivial) : (R.M g \ N).Countable := by sorry
