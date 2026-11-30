-- Prove2me | Theorems.hex_90.hex_a2.Thm_P2M_Formalism_MainNotions_DIV_twist_admissible_of_good_twists__2a72a179781e
-- name    : P2M_Formalism_MainNotions_DIV_twist_admissible_of_good_twists__2a72a179781e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:13.689136+00:00
-- url     : https://prove2.me/theorems/90a2f7fc-213e-5664-9c42-5ac5520ec930
-- title:
--   P2 M Formalism Main Notions DIV twist admissible of good twists  2a72a179781e: P2 M Formalism Main Notions DIV twist admissible of good twists  2a72a179781e
-- statement:
--   The P2 M Formalism Main Notions DIV twist admissible of good twists  2a72a179781e construction uses the P2 M Formalism Main Notions DIV twist admissible of good twists  2a72a179781e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/PropositionATypePrimesAdmissible.lean#L146-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/PropositionATypePrimesAdmissible.lean#L146-L146

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_9a.hex_67.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NoBoundaryComponentOfAbelianAtGenericPoints
import Definitions.hex_69.hex_c7.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutDivD
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_c5.hex_fc.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputBounds
import Definitions.hex_54.hex_ea.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GeometricGenericity
import Definitions.hex_38.hex_2f.Def_Formalism_SharpRestriction_Divisibility_IsotypicCorollary
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)

theorem P2M_Formalism_MainNotions_DIV_twist_admissible_of_good_twists__2a72a179781e (h : TwGoodAt D nch X.I) : LiftErrorLocal.adm8 D X := by sorry

alias «Formalism».«MainNotions».«DIV».«twist_admissible_of_good_twists'» := P2M_Formalism_MainNotions_DIV_twist_admissible_of_good_twists__2a72a179781e
