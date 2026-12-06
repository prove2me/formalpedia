-- Prove2me | Theorems.hex_cb.hex_08.Thm_GlobalTheory_FullRankCoinv_LeftScale_matInt_smul
-- name    : GlobalTheory.FullRankCoinv.LeftScale.matInt_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:48:20.309628+00:00
-- url     : https://prove2.me/theorems/cb088d3f-1759-5298-a1dc-085cd1fdfb8d
-- title:
--   Left Scale: mat Int smul
-- statement:
--   The Left Scale construction uses the mat Int smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatIntIndicatorNeZero.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatIntIndicatorNeZero.lean#L50-L54

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOfMemSB
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankCoinvariantInducedIso
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_ed.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatIntIndicatorNeZero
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

theorem GlobalTheory.FullRankCoinv.LeftScale.matInt_smul [MeasurableSpace k] (ν : Measure k) {n d : ℕ} (c : ℂ) (φ : Matrix (Fin n) (Fin d) k → ℂ) :
    matInt ν (c • φ) = c * matInt ν φ := by sorry
