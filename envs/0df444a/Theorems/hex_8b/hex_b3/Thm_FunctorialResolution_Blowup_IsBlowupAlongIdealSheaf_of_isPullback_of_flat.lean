-- Prove2me | Theorems.hex_8b.hex_b3.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_of_isPullback_of_flat
-- name    : FunctorialResolution.Blowup.IsBlowupAlongIdealSheaf.of_isPullback_of_flat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:06:33.313157+00:00
-- url     : https://prove2.me/theorems/8bb3bffd-cf35-50e5-b80e-d4c1dffcb5bc
-- title:
--   Is Blowup Along Ideal Sheaf: of is Pullback of flat
-- statement:
--   The Is Blowup Along Ideal Sheaf construction uses the of is Pullback of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformCharts/BlowupFlatBaseChange.lean#L97-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrictTransformCharts/BlowupFlatBaseChange.lean#L97-L103

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_c1.hex_44.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupFlatBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open FunctorialResolution FunctorialResolution.EmbeddedResolution

theorem FunctorialResolution.Blowup.IsBlowupAlongIdealSheaf.of_isPullback_of_flat {X Y B P : Scheme.{u}} {π : B ⟶ X}
    {J : X.IdealSheafData} (h : FunctorialResolution.Blowup.IsBlowupAlongIdealSheaf π J) (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    {p : P ⟶ B} {q : P ⟶ Y} (hsq : IsPullback p q π g) :
    FunctorialResolution.Blowup.IsBlowupAlongIdealSheaf q (J.comap g) := by sorry
