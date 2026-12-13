-- Prove2me | Theorems.hex_a5.hex_4b.Thm_Erdos910_Rudin_inter_separator_nonempty_of_isPreconnected
-- name    : Erdos910.Rudin.inter_separator_nonempty_of_isPreconnected
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:09.807928+00:00
-- url     : https://prove2.me/theorems/a54b38d5-9787-5f54-94f0-86a3ef7ef806
-- title:
--   A dense connected set meets every separator
-- statement:
--   Let $N \subseteq K$ be preconnected and dense in $K$ (that is, $K \subseteq \overline N$), and let $F$ be a separator of $K$. Then
--   $$N \cap F \ne \emptyset.$$
--   A *separator* (Rudin's separating set) of $K$ is a closed $F \subseteq K$ such that $K \setminus F$ is not connected (`IsSeparator`).
--
--   _Role:_ one direction of the characterisation of connected subsets of $I$ by separators.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Separators.lean#L28-L39

import Mathlib
import Definitions.hex_8a.hex_a2.Def_Rudin_Separators

open Set Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [TopologicalSpace E]

theorem Erdos910.Rudin.inter_separator_nonempty_of_isPreconnected {K N F : Set E} (hN : IsPreconnected N)
    (hNK : N ⊆ K) (hdense : K ⊆ closure N) (hF : IsSeparator K F) : (N ∩ F).Nonempty := by sorry
