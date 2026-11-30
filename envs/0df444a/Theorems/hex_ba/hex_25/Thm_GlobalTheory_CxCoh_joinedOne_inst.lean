-- Prove2me | Theorems.hex_ba.hex_25.Thm_GlobalTheory_CxCoh_joinedOne_inst
-- name    : GlobalTheory.CxCoh.joinedOne_inst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:49:52.574225+00:00
-- url     : https://prove2.me/theorems/ba25d637-7ccd-585f-af19-6dce9965152c
-- title:
--   Cx Coh: joined One inst
-- statement:
--   The Cx Coh construction uses the joined One inst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JoinedMapsAgreeCohomologyZeroOneInstances.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JoinedMapsAgreeCohomologyZeroOneInstances.lean#L74-L75

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_4a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedMapsAgreeCohomologyZeroOneInstances
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory
open GlobalTheory GlobalTheory.CxCoh

theorem GlobalTheory.CxCoh.joinedOne_inst : JoinedOne.{1, 1} ∧ JoinedOne.{1, 0} ∧ JoinedOne.{0, 0} := by sorry
