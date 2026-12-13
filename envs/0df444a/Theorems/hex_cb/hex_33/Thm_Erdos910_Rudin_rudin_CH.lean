-- Prove2me | Theorems.hex_cb.hex_33.Thm_Erdos910_Rudin_rudin_CH
-- name    : Erdos910.Rudin.rudin_CH
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:28:17.555863+00:00
-- url     : https://prove2.me/theorems/cb3381bd-9c2d-53d4-bfba-1af56588d2c1
-- title:
--   Rudin's theorem: under CH there is a connected plane set M such that M \ N is countable for every nondegenerate connected N ⊆ M
-- statement:
--   Assume the continuum hypothesis $\aleph_1 = \mathfrak{c}$. Then there is a set $M \subseteq \mathbb{R}^2$ such that
--
--   * $M$ is connected and has at least two points, and
--   * for every connected subset $N \subseteq M$ with at least two points, the set $M \setminus N$ is countable.
--
--   The statement is universe-polymorphic in the cardinals used for CH, exactly as `erdos_910.variants.rudin_CH` in google-deepmind/formal-conjectures (`FormalConjectures/ErdosProblems/910.lean`). CH is a hypothesis, not an axiom.
--
--   _Role:_ M. E. Rudin, *A connected subset of the plane*, Fund. Math. 46 (1958), 15–24. Erdős reported that this answers both questions of Erdős Problem 910 in the negative under CH.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Assembly.lean#L95-L100

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools
import Definitions.hex_29.hex_db.Def_Rudin_Continuum_Lemma4

open Set Metric Topology Cardinal
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]

theorem Erdos910.Rudin.rudin_CH : (ℵ₁ = 𝔠) → ∃ M : Set (EuclideanSpace ℝ (Fin 2)), IsConnected M ∧
    M.Nontrivial ∧ ∀ N ⊆ M, IsConnected N → N.Nontrivial → (M \ N).Countable := by sorry
