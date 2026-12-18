-- Prove2me | Theorems.hex_9b.hex_a3.Thm_TuzaBelowEightThirds_TuzaEndToEnd_fourFace_covers_anchored
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.fourFace_covers_anchored
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:53:47.099726+00:00
-- url     : https://prove2.me/theorems/9ba36918-9d8a-53fb-bef0-1def6c1cf166
-- title:
--   Base and extra edges of a four-face domain cover every anchored triangle
-- statement:
--   Let $\mathrm{fc} : \mathrm{FourFaceCase}(V, T_1, T_2, T_3, T_4)$ be a classified four-face domain, and let $T \subseteq V$ be a 3-element vertex set anchored in this domain, meaning that $E(T)$ intersects each of the three option edge unions $E(T_1) \cup E(T_3)$, $E(T_1) \cup E(T_4)$, and $E(T_2) \cup E(T_4)$. Then
--
--   $$
--   E(T) \cap \bigl(\mathrm{fourFaceBase}(\mathrm{fc}) \cup \mathrm{fourFaceExtra}(\mathrm{fc})\bigr) \ne \emptyset.
--   $$
--
--   This verifies that the local cover contribution of every four-face domain hits every triangle anchored in that domain during the construction of the regional triangle cover.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix A (TuzaAppendixA.lean)

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.fourFace_covers_anchored {T₁ T₂ T₃ T₄ T : Finset V}
    (fc : FourFaceCase V T₁ T₂ T₃ T₄) (hT : T.card = 3)
    (h13 : ¬ Disjoint (triEdges T) (triEdges T₁ ∪ triEdges T₃))
    (h14 : ¬ Disjoint (triEdges T) (triEdges T₁ ∪ triEdges T₄))
    (h24 : ¬ Disjoint (triEdges T) (triEdges T₂ ∪ triEdges T₄)) :
    ¬ Disjoint (triEdges T) (fourFaceBase fc ∪ fourFaceExtra fc) := by sorry
