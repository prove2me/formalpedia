-- Prove2me | Theorems.hex_65.hex_b6.Thm_Formalism_MainNotions_DIV_orbit_content_admissible_of
-- name    : Formalism.MainNotions.DIV.orbit_content_admissible_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:21:27.111932+00:00
-- url     : https://prove2.me/theorems/65b6a15f-f0bb-5483-a1a4-9571bcc68d3e
-- title:
--   DIV: orbit content admissible of
-- statement:
--   The DIV construction uses the orbit content admissible of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/PropositionATypePrimesAdmissible.lean#L379-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/PropositionATypePrimesAdmissible.lean#L379-L380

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
variable {D : D7} {CH : NChoice D} {Xd : DivX D}

theorem Formalism.MainNotions.DIV.orbit_content_admissible_of (O : PDVN.ONObj D CH Xd) (C6 : ℝ) (h : CartierLocalBounds.Conclusion5 D Xd O.X.P6 O.c6 C6)
    (h' : CartierLocalBounds.Conclusion5 D Xd O.X'.P6 O.c6' C6) : PDVN.OrbitContentCond O C6 := by sorry
