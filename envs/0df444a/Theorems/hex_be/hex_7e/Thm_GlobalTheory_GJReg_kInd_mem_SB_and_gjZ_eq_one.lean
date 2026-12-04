-- Prove2me | Theorems.hex_be.hex_7e.Thm_GlobalTheory_GJReg_kInd_mem_SB_and_gjZ_eq_one
-- name    : GlobalTheory.GJReg.kInd_mem_SB_and_gjZ_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:18:23.733797+00:00
-- url     : https://prove2.me/theorems/be7ec02e-a8bf-5218-b883-0f0438663e20
-- title:
--   GJReg: k Ind mem SB and gj Z eq one
-- statement:
--   The GJReg construction uses the k Ind mem SB and gj Z eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedSphericalZetaIntegralOne.lean#L12-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedSphericalZetaIntegralOne.lean#L12-L56

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_21.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedSphericalZetaIntegralOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open GlobalTheory GlobalTheory.GJReg

theorem GlobalTheory.GJReg.kInd_mem_SB_and_gjZ_eq_one : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k]
    [BorelSpace k] (n : ℕ) (ν : kˣ →* ℂˣ) (s : ℂ), IsUnram ν →
    kInd k n ∈ SB (Matrix (Fin n) (Fin n) k) ∧ gjZ ν s (kInd k n) = 1 := by sorry
