-- Prove2me | Theorems.hex_c6.hex_8b.Thm_GlobalTheory_Katz_PullQuasiLog_intBy_le_one
-- name    : GlobalTheory.Katz.PullQuasiLog.intBy_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:16.820771+00:00
-- url     : https://prove2.me/theorems/c68ba44c-aecf-54b9-990f-226af9506c2e
-- title:
--   Pull Quasi Log: int By le one
-- statement:
--   The Pull Quasi Log construction uses the int By le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffSubstZero.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffSubstZero.lean#L23-L27

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_e2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalTwoGroupsRulesStatement
import Definitions.hex_9a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstSubSubstIntegralOfIntegralDifferentialStatement
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesReductionModPrimeRulesStatement
import Definitions.hex_80.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralReducingToMvPowerSeriesSubstStatement
import Definitions.hex_16.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffSubstZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Katz GlobalTheory.Katz.PullQuasiLog

theorem GlobalTheory.Katz.PullQuasiLog.intBy_le_one (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] {σ : Type}
    (c : WittVector p k) : intBy p k σ c ≤ intBy p k σ 1 := by sorry
