-- Prove2me | Theorems.hex_60.hex_d5.Thm_GlobalTheory_CoverDS_admissibleDiscreteSeries_of_hasParam
-- name    : GlobalTheory.CoverDS.admissibleDiscreteSeries_of_hasParam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:02:07.754058+00:00
-- url     : https://prove2.me/theorems/60d5dc19-d169-5c75-b4a2-f2645ee19041
-- title:
--   Cover DS: admissible Discrete Series of has Param
-- statement:
--   The Cover DS construction uses the admissible Discrete Series of has Param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/AdmissibleDiscreteSeriesOfHasParam.lean#L261-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/AdmissibleDiscreteSeriesOfHasParam.lean#L261-L263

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

theorem GlobalTheory.CoverDS.admissibleDiscreteSeries_of_hasParam (H : DiscreteSeriesCover) (X : ProvA)
    (h : ∀ (p q : ℕ) (lam : Ix p q → ℚ), IsParam lam → HasParam (X.ds p q lam) lam) : Formalism.MainNotions.SchurIrreducible.DiscreteSeriesBlattner X := by sorry
