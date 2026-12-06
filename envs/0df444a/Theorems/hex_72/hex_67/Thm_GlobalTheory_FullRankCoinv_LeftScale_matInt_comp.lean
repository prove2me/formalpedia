-- Prove2me | Theorems.hex_72.hex_67.Thm_GlobalTheory_FullRankCoinv_LeftScale_matInt_comp
-- name    : GlobalTheory.FullRankCoinv.LeftScale.matInt_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:52:43.718588+00:00
-- url     : https://prove2.me/theorems/7267799b-baae-5a33-b65d-d9079b88216d
-- title:
--   Left Scale: mat Int comp
-- statement:
--   The Left Scale construction uses the mat Int comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOfMemSB.lean#L25-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOfMemSB.lean#L25-L50

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOfMemSB
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.LeftScale
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.FullRankCoinv.LeftScale.matInt_comp [MeasurableSpace k] [BorelSpace k] (ν : Measure k) [ν.IsAddHaarMeasure] {n d : ℕ}
    (A : GL (Fin n) k) (h : GL (Fin d) k) (φ : Matrix (Fin n) (Fin d) k → ℂ) :
    ((nabs k (gdet A) ^ d * nabs k (gdet h) ^ n : ℝ) : ℂ) * matInt ν (fun Y : Matrix (Fin n) (Fin d) k => φ (A.val * Y * h.val)) =
      matInt ν φ := by sorry
