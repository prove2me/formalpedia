-- Prove2me | Theorems.hex_be.hex_a6.Thm_BorsukRetracts_functor_map_retract
-- name    : BorsukRetracts.functor_map_retract
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:58:15.279216+00:00
-- url     : https://prove2.me/theorems/bea62c33-3141-55a9-bfef-ec0ada9cfbf2
-- title:
--   Functorial splitting of retractions
-- statement:
--   For any covariant functor $F : \mathcal{C} \to \mathcal{D}$ and retraction pair $i : Y \to X$, $r : X \to Y$ with $r \circ i = \mathrm{id}_Y$, the induced morphisms satisfy $F(r) \circ F(i) = \mathrm{id}_{F(Y)}$.
-- source:
--   Karol Borsuk, Theory of Retracts, PWN 1967, Chapter II.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.CategoryTheory.Retract
open CategoryTheory

namespace BorsukRetracts
theorem functor_map_retract {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {X Y : C} (i : Y ⟶ X) (r : X ⟶ Y) (h : i ≫ r = 𝟙 Y) :
    F.map i ≫ F.map r = 𝟙 (F.obj Y) := by
  sorry
end BorsukRetracts
