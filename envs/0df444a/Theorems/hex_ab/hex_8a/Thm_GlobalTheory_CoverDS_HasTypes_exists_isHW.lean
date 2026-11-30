-- Prove2me | Theorems.hex_ab.hex_8a.Thm_GlobalTheory_CoverDS_HasTypes_exists_isHW
-- name    : GlobalTheory.CoverDS.HasTypes.exists_isHW
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:27:42.796057+00:00
-- url     : https://prove2.me/theorems/ab8a88b2-77bd-503c-9e78-e6de05ea4add
-- title:
--   Has Types: exists is HW
-- statement:
--   The Has Types construction uses the exists is HW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/AdmissibleDiscreteSeriesOfHasParam.lean#L176-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/AdmissibleDiscreteSeriesOfHasParam.lean#L176-L183

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.L2.Theta Matrix
noncomputable section
open GlobalTheory GlobalTheory.CoverDS
open GlobalTheory.Published
variable {p q : ℕ} {T : GrpData p q}

theorem GlobalTheory.CoverDS.HasTypes.exists_isHW {R : DSRep T} {lam : Ix p q → ℚ} (h : HasTypes R lam) :
    ∃ v, IsHW R.HK.act (blattner lam) v := by sorry
