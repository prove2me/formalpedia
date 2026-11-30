-- Prove2me | Theorems.hex_9d.hex_2d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_gLinv_map
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.gLinv_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:42:53.553269+00:00
-- url     : https://prove2.me/theorems/9d2d8ce3-0113-563a-8e57-088fd734d3a2
-- title:
--   Standard Monomial Space: g Linv map
-- statement:
--   The Standard Monomial Space construction uses the g Linv map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L98-L102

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.gLinv_map (f : R →+* R') (n : ℕ) : (lMap f n).mapMatrix (gLinv R n) = gLinv R' n := by sorry
