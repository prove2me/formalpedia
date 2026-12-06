-- Prove2me | Theorems.hex_b8.hex_ae.Thm_GlobalTheory_BigTop_famHyp_of_working_duty
-- name    : GlobalTheory.BigTop.famHyp_of_working_duty
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T21:20:57.464673+00:00
-- url     : https://prove2.me/theorems/b8ae6e49-ef1e-539f-8d3f-9c117f5c3410
-- title:
--   Big Top: fam Hyp of working duty
-- statement:
--   The Big Top construction uses the fam Hyp of working duty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FamilyHypothesesOfWorkingClassSevenDuties.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FamilyHypothesesOfWorkingClassSevenDuties.lean#L9-L14

import Mathlib
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_89.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TupleReadBaseTupleEqFamily
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DutySevenLibrary
import Definitions.hex_32.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyHypothesesOfWorkingClassSevenDuties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX
open GlobalTheory GlobalTheory.BigTop

theorem GlobalTheory.BigTop.famHyp_of_working_duty : ∀ (𝒜 : FamClass) (eps : ℝ) (Fm : FamP eps),
    GlobalTheory.Fc.W3 𝒜 Fm → GlobalTheory.EX.DQ.Duty7 Fm → GlobalTheory.BigTop.FamHyp Fm := by sorry
