-- Prove2me | Theorems.hex_be.hex_b4.Thm_Erdos910_Rudin_not_isPreconnected_of_sep
-- name    : Erdos910.Rudin.not_isPreconnected_of_sep
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:48.567451+00:00
-- url     : https://prove2.me/theorems/beb4800b-4f97-5aad-85a7-797ff04bf77f
-- title:
--   A union of two separated sets is disconnected
-- statement:
--   If $Y = P_1 \cup P_2$ with $P_1, P_2$ nonempty, $\overline{P_1} \cap P_2 = \emptyset$ and $P_1 \cap \overline{P_2} = \emptyset$, then $Y$ is not preconnected.
--
--   _Role:_ elementary topology.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Case2Tools.lean#L108-L124

import Mathlib
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {X : Type} [TopologicalSpace X]

theorem Erdos910.Rudin.not_isPreconnected_of_sep {Y P₁ P₂ : Set X} (hY : Y = P₁ ∪ P₂)
    (h1 : Disjoint (closure P₁) P₂) (h2 : Disjoint P₁ (closure P₂)) (n1 : P₁.Nonempty)
    (n2 : P₂.Nonempty) : ¬ IsPreconnected Y := by sorry
