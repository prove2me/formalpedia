-- Prove2me | Theorems.hex_4c.hex_f2.Thm_GlobalTheory_GJReg_exists_regGJ
-- name    : GlobalTheory.GJReg.exists_regGJ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:55:00.849642+00:00
-- url     : https://prove2.me/theorems/4cf25ef6-25b7-5407-beac-1818c24ac09e
-- title:
--   GJReg: exists reg GJ
-- statement:
--   The GJReg construction uses the exists reg GJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedCharacterNormalizedEquivariantFunction.lean#L193-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedCharacterNormalizedEquivariantFunction.lean#L193-L197

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_2d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralEquivariantNonzeroStatement
import Definitions.hex_e5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalSchwartzLatticeCombinationStatement
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzAveragingLeftInvariantStatement
import Definitions.hex_c5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIdentityAnalyticContinuationStatement
import Definitions.hex_fa.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedSphericalZetaIntegralOneStatement
import Definitions.hex_16.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCharacterNormalizedEquivariantFunction
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_StepData_MaxM_intM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
noncomputable section
open GlobalTheory GlobalTheory.GJReg

theorem GlobalTheory.GJReg.exists_regGJ : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ν : kˣ →* ℂˣ) (z : ℂ), IsSmU ν → IsUnram ν →
    ∃ l : (Matrix (Fin n) (Fin n) k → ℂ) → ℂ, IsEqv ν z l ∧ l ((intM k (Fin n) (Fin n)).indicator 1) = 1 := by sorry
