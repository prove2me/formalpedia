-- Prove2me | Theorems.hex_82.hex_db.Thm_P2M_FunctorialResolution_EmbeddedResolution_ChartPushforward_strictTransformIso_hom_comp_strictTransform__fa3bcdf96469
-- name    : P2M_FunctorialResolution_EmbeddedResolution_ChartPushforward_strictTransformIso_hom_comp_strictTransform__fa3bcdf96469
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:52:32.80211+00:00
-- url     : https://prove2.me/theorems/82db904e-b48b-51b2-a194-0449b88b7f32
-- title:
--   P2 M Functorial Resolution Embedded Resolution Chart Pushforward strict Transform Iso hom comp strict Transform  fa3bcdf96469: P2 M Functorial Resolution Embedded Resolution Chart Pushforward strict T
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution Chart Pushforward strict Transform Iso hom comp strict Transform  fa3bcdf96469 construction uses the P2 M Functorial Resolution Embedded Resolution Chart Pushforward strict Transform Iso hom comp strict Transform  fa3bcdf96469 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/ChartPushforward.lean#L189-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/ChartPushforward.lean#L189-L191

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_21.hex_80.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ClosedEmbedding_StrictTransformClosedImmersion
import Definitions.hex_a3.hex_da.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DetachedLocus
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_7e.hex_dc.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_StrictTransformTower
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_e6.hex_a7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_ChartPushforward
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
open FunctorialResolution.EmbeddedResolution.ChartPushforward
variable {S S' : EmbeddedBlowupSequence k Y pY}

theorem P2M_FunctorialResolution_EmbeddedResolution_ChartPushforward_strictTransformIso_hom_comp_strictTransform__fa3bcdf96469 (P : ChartPushforward S S') (i : ℕ) (hi : i ≤ S'.length) :
    (P.strictTransformIso i hi).hom ≫ S'.strictTransformι i = S.strictTransformι i ≫ P.levelMap i hi := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«ChartPushforward».«strictTransformIso_hom_comp_strictTransformι» := P2M_FunctorialResolution_EmbeddedResolution_ChartPushforward_strictTransformIso_hom_comp_strictTransform__fa3bcdf96469
