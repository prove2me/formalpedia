-- Prove2me | Theorems.hex_b5.hex_f0.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_coefL_injective
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.coefL_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:46:03.020132+00:00
-- url     : https://prove2.me/theorems/b5f0060a-12d1-5022-a6cc-c21463a0fcdc
-- title:
--   Standard Monomial Space: coef L injective
-- statement:
--   The Standard Monomial Space construction uses the coef L injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L290-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L290-L297

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
variable {R : Type} [CommRing R]

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.coefL_injective [IsDomain R] (n : ℕ) : Function.Injective (coefL R n) := by sorry
