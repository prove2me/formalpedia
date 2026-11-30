-- Prove2me | Theorems.hex_8a.hex_2e.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_twistMat_suppIn
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.twistMat_suppIn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:34:00.303603+00:00
-- url     : https://prove2.me/theorems/8a2e7667-4ba8-5f67-9c59-ad48b8aa4163
-- title:
--   Standard Monomial Space: twist Mat supp In
-- statement:
--   The Standard Monomial Space construction uses the twist Mat supp In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L188-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L188-L199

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.twistMat_suppIn (n : ℕ) (j : Fin n) (k : ℤ) (a b : Fin n) :
    SuppIn ({0, k} : Set ℤ) (twistMat R n j k a b) := by sorry
