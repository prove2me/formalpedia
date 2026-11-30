-- Prove2me | Theorems.hex_8d.hex_d6.Thm_Formalism_MainNotions_S_le_of_le_four_mul_of_mul_le_chain
-- name    : Formalism.MainNotions.S.le_of_le_four_mul_of_mul_le_chain
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:52:51.287139+00:00
-- url     : https://prove2.me/theorems/8dd6c51a-2a21-5a8f-bf32-7a322fa04aa3
-- title:
--   S: le of le four mul of mul le chain
-- statement:
--   The S construction uses the le of le four mul of mul le chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StandingHypothesesHoldFamily.lean#L305-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StandingHypothesesHoldFamily.lean#L305-L310

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.S.le_of_le_four_mul_of_mul_le_chain {v k Del Cl m b1 B : ℝ} (hk : 0 ≤ k) (hDel : 0 ≤ Del) (hCl : 2 ≤ Cl) (hm : 2 ≤ m)
    (v1 : v ≤ 4 * k * Del) (h1 : Cl * (m * k * Del) ≤ b1) (h2 : b1 ≤ B) : v ≤ B := by sorry
