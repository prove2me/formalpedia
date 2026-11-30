-- Prove2me | Theorems.hex_a3.hex_e5.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_twistMat_map_apply
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.twistMat_map_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:46:32.128461+00:00
-- url     : https://prove2.me/theorems/a3e5cbc3-7745-571c-a814-80f695bb79d5
-- title:
--   Standard Monomial Space: twist Mat map apply
-- statement:
--   The Standard Monomial Space construction uses the twist Mat map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L115-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L115-L117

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.twistMat_map_apply (f : R →+* R') (n : ℕ) (j : Fin n) (k : ℤ) (a b : Fin n) :
    lMap f n (twistMat R n j k a b) = twistMat R' n j k a b := by sorry
