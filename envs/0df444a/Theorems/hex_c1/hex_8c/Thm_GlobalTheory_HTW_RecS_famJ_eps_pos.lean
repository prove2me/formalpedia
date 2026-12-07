-- Prove2me | Theorems.hex_c1.hex_8c.Thm_GlobalTheory_HTW_RecS_famJ_eps_pos
-- name    : GlobalTheory.HTW.RecS.famJ_eps_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:37:30.211289+00:00
-- url     : https://prove2.me/theorems/c18c60e9-33e3-5fb7-990b-c45feef9ed08
-- title:
--   Rec S: fam J eps pos
-- statement:
--   The Rec S construction uses the fam J eps pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FamJEpsPos.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FamJEpsPos.lean#L20-L23

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_46.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HodgeTateJumpsAtModulesForSign
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_d4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertLongOrbitWordConditionsOfLargeScaleStatement
import Definitions.hex_bb.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPrimeWordConditionsOfLargeScaleStatement
import Definitions.hex_4f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FamJEpsPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.RecS

theorem GlobalTheory.HTW.RecS.famJ_eps_pos {eps : ℝ} (Fm : FamP eps) : 0 < eps := by sorry
