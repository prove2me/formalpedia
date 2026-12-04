-- Prove2me | Theorems.hex_c1.hex_e4.Thm_GlobalTheory_Katz_PullQuasiLog_elim_const
-- name    : GlobalTheory.Katz.PullQuasiLog.elim_const
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:28.211049+00:00
-- url     : https://prove2.me/theorems/c1e4164c-3602-59e4-8225-49281da4eac7
-- title:
--   Pull Quasi Log: elim const
-- statement:
--   The Pull Quasi Log construction uses the elim const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffSubstZero.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffSubstZero.lean#L34-L36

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

theorem GlobalTheory.Katz.PullQuasiLog.elim_const {R : Type} [CommRing R] {d : ℕ} {τ : Type} {u v : Fin d → MvPowerSeries τ R}
    (hu : ∀ i, constantCoeff (u i) = 0) (hv : ∀ i, constantCoeff (v i) = 0) :
    ∀ s, constantCoeff (Sum.elim u v s) = 0 := by sorry
