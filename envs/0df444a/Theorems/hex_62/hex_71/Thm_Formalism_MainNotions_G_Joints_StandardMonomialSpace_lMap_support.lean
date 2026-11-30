-- Prove2me | Theorems.hex_62.hex_71.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lMap_support
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.lMap_support
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:42:58.52561+00:00
-- url     : https://prove2.me/theorems/6271f2d7-455e-5373-9936-2f88cb0dc895
-- title:
--   Standard Monomial Space: l Map support
-- statement:
--   The Standard Monomial Space construction uses the l Map support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L85-L89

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
variable {R R' : Type} [CommRing R] [CommRing R']

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.lMap_support [IsDomain R'] (f : R →+* R') (hf : Function.Injective f) (n : ℕ) (x : GLLaurent R n) :
    (lMap f n x).coeff.support = x.coeff.support := by sorry
