-- Prove2me | Theorems.hex_88.hex_c4.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_genMat_eq
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.genMat_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:42:53.055248+00:00
-- url     : https://prove2.me/theorems/88c42552-438e-565f-b21f-77c32f7775d8
-- title:
--   Standard Monomial Space: gen Mat eq
-- statement:
--   The Standard Monomial Space construction uses the gen Mat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L16-L17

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.genMat_eq (R : Type) [CommRing R] (n : ℕ) : genMat R n = Matrix.mvPolynomialX (Fin n) (Fin n) R := by sorry
