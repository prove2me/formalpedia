-- Prove2me | Theorems.hex_a7.hex_84.Thm_PositivityTheory_ResPlug_WeightsCompactStabilizer_strictTransform_eq_blowup
-- name    : PositivityTheory.ResPlug.WeightsCompactStabilizer.strictTransform_eq_blowup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:36:01.985437+00:00
-- url     : https://prove2.me/theorems/a7840ce5-8426-5d4b-a74e-69990b3b8e55
-- title:
--   Weights Compact Stabilizer: strict Transform eq blowup
-- statement:
--   The Weights Compact Stabilizer construction uses the strict Transform eq blowup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/SupportStrictTransformUnion.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ResolutionCharZero/SupportStrictTransformUnion.lean#L20-L21

import Mathlib
import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_f3.hex_3f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_TransformedBoundaryComponents
import Definitions.hex_67.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MarkedBlowupSequenceBoundary
import Definitions.hex_e3.hex_71.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_SupportStrictTransformUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.WeightsCompactStabilizer
open FunctorialResolution

theorem PositivityTheory.ResPlug.WeightsCompactStabilizer.strictTransform_eq_blowup {X X₁ : Scheme.{0}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    strictTransform π Z D = Blowup.strictTransform π Z D := by sorry
