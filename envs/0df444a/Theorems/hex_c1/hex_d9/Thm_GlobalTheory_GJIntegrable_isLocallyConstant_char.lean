-- Prove2me | Theorems.hex_c1.hex_d9.Thm_GlobalTheory_GJIntegrable_isLocallyConstant_char
-- name    : GlobalTheory.GJIntegrable.isLocallyConstant_char
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:24:49.762484+00:00
-- url     : https://prove2.me/theorems/c1d9057a-25f6-5604-beb2-be0cf8a0f359
-- title:
--   GJIntegrable: is Locally Constant char
-- statement:
--   The GJIntegrable construction uses the is Locally Constant char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableZetaIntegralMatrixSchwartz.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableZetaIntegralMatrixSchwartz.lean#L42-L50

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_72.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableDetPowIndicatorIntegerGlStatement
import Definitions.hex_ce.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableZetaIntegralMatrixSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
noncomputable section
open GlobalTheory GlobalTheory.GJIntegrable
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.GJIntegrable.isLocallyConstant_char {ν : kˣ →* ℂˣ} (hν : IsOpen (ν.ker : Set kˣ)) :
    IsLocallyConstant fun x : kˣ => ((ν x : ℂˣ) : ℂ) := by sorry
