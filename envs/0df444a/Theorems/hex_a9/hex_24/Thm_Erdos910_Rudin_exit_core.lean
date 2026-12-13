-- Prove2me | Theorems.hex_a9.hex_24.Thm_Erdos910_Rudin_exit_core
-- name    : Erdos910.Rudin.exit_core
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:41.684271+00:00
-- url     : https://prove2.me/theorems/a924d2fe-f371-5d16-b8ac-972702504d91
-- title:
--   Exit point, one-sided form
-- statement:
--   Let $g$ be continuous on $[a, b]$, $U$ a set that agrees with an open set $O$ along $g$, and $S_c$ closed with $\overline U \cap S_c \subseteq U$ along $g$. If $g(a) \in U \cap S_c$ and $g(b) \notin U \cap S_c$, then there is $p \in [a, b]$ with $g(p) \in U \setminus S_c$ and $g([a, p]) \subseteq U$.
--
--   _Role:_ the core of the exit point lemma.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Case2Tools.lean#L25-L74

import Mathlib
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {X : Type} [TopologicalSpace X]

theorem Erdos910.Rudin.exit_core {g : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    {U O Sc : Set X} (hO : IsOpen O) (hUO : ∀ x ∈ Icc a b, g x ∈ U ↔ g x ∈ O)
    (hSc : IsClosed Sc) (hcl : ∀ x ∈ Icc a b, g x ∈ closure U → g x ∈ Sc → g x ∈ U)
    (ha : g a ∈ U) (haS : g a ∈ Sc) (hb : ¬ (g b ∈ U ∧ g b ∈ Sc)) :
    ∃ p ∈ Icc a b, g p ∈ U ∧ g p ∉ Sc ∧ ∀ x ∈ Icc a p, g x ∈ U := by sorry
