-- Prove2me | Theorems.hex_89.hex_c2.Thm_FunctorialResolution_Blowup_blowup_isBlowupAlongIdealSheaf_proj
-- name    : FunctorialResolution.Blowup.blowup.isBlowupAlongIdealSheaf_proj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:47:14.86107+00:00
-- url     : https://prove2.me/theorems/89c2d717-a29a-5ec9-aba9-26dab040a691
-- title:
--   blowup: is Blowup Along Ideal Sheaf proj
-- statement:
--   The blowup construction uses the is Blowup Along Ideal Sheaf proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/Foundations/Blowup/BlowupExistence.lean#L721-L723
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/Foundations/Blowup/BlowupExistence.lean#L721-L723

import Mathlib
import Definitions.hex_8c.hex_17.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowup
import Definitions.hex_45.hex_83.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversal
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_6e.hex_6a.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupCartier
import Definitions.hex_56.hex_92.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupOpenCover
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_7f.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Schemes_SchemeMorphismProperties
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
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
open FunctorialResolution FunctorialResolution.Blowup

theorem FunctorialResolution.Blowup.blowup.isBlowupAlongIdealSheaf_proj {X : Scheme.{u}} (I : X.IdealSheafData) :
    IsBlowupAlongIdealSheaf (blowup.proj I) I := by sorry
