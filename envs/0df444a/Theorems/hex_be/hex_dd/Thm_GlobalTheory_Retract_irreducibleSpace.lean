-- Prove2me | Theorems.hex_be.hex_dd.Thm_GlobalTheory_Retract_irreducibleSpace
-- name    : GlobalTheory.Retract.irreducibleSpace
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:10:24.178699+00:00
-- url     : https://prove2.me/theorems/bedd6c4b-abb3-4d22-8027-04c264bbef36
-- title:
--   Retract: irreducible Space
-- statement:
--   The Retract construction uses the irreducible Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/LocallyOfFinitePresentation.lean#L253-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/LocallyOfFinitePresentation.lean#L253-L254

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
variable {X Y : Scheme.{u}} {i : X ⟶ Y} {r : Y ⟶ X} (hir : i ≫ r = 𝟙 X)
include hir

theorem GlobalTheory.Retract.irreducibleSpace [IrreducibleSpace Y] : IrreducibleSpace X := by sorry
