-- Prove2me | Theorems.hex_84.hex_6e.Thm_GlobalTheory_Retract_locallyOfFinitePresentation
-- name    : GlobalTheory.Retract.locallyOfFinitePresentation
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:12:58.924712+00:00
-- url     : https://prove2.me/theorems/846ea646-3b0b-46b6-9869-649386157d4c
-- title:
--   Retract: locally Of Finite Presentation
-- statement:
--   The Retract construction uses the locally Of Finite Presentation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/LocallyOfFinitePresentation.lean#L202-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/LocallyOfFinitePresentation.lean#L202-L206

import Mathlib
import Definitions.hex_be.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
universe u
open GlobalTheory GlobalTheory.Retract
variable {X Y S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S} {i : X ⟶ Y} {r : Y ⟶ X}
variable (hir : i ≫ r = 𝟙 X) (hr : r ≫ f = g)
include hir hr

theorem GlobalTheory.Retract.locallyOfFinitePresentation [hg : LocallyOfFinitePresentation g] :
    LocallyOfFinitePresentation f := by sorry
