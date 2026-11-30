-- Prove2me | Theorems.hex_4e.hex_0d.Thm_GlobalTheory_CoverDS_kFin_map
-- name    : GlobalTheory.CoverDS.kFin_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:35:58.572907+00:00
-- url     : https://prove2.me/theorems/4e0d8376-efec-581e-8fdd-784e028d3780
-- title:
--   Cover DS: k Fin map
-- statement:
--   The Cover DS construction uses the k Fin map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/AdmissibleDiscreteSeriesOfHasParam.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/AdmissibleDiscreteSeriesOfHasParam.lean#L78-L85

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

theorem GlobalTheory.CoverDS.kFin_map {R R' : DSRep T} (U : R.U.H ≃ₗᵢ[ℂ] R'.U.H) (hU : ∀ g x, U (R.U.π g x) = R'.U.π g (U x))
    {x : R.U.H} (hx : KFin T R.U.π x) : KFin T R'.U.π (U x) := by sorry
