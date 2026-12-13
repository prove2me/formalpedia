-- Prove2me | Theorems.hex_ad.hex_58.Thm_GlobalTheory_LatAlgebraic_natAbs_discr_of_finrank_one
-- name    : GlobalTheory.LatAlgebraic.natAbs_discr_of_finrank_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:43:18.836437+00:00
-- url     : https://prove2.me/theorems/ad58718a-d996-5c65-93c0-7255d813c108
-- title:
--   Lat Algebraic: nat Abs discr of finrank one
-- statement:
--   The Lat Algebraic construction uses the nat Abs discr of finrank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmPeriodConstantEqOfCardCmType.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmPeriodConstantEqOfCardCmType.lean#L11-L16

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_db.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodConstantEqOfCardCmType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.LatAlgebraic

theorem GlobalTheory.LatAlgebraic.natAbs_discr_of_finrank_one (F : Type) [Field F] [NumberField F] (h : Module.finrank ℚ F = 1) :
    (discr F).natAbs = 1 := by sorry
