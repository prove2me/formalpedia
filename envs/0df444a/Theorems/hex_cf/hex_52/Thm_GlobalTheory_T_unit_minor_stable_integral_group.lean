-- Prove2me | Theorems.hex_cf.hex_52.Thm_GlobalTheory_T_unit_minor_stable_integral_group
-- name    : GlobalTheory.T.unit_minor_stable_integral_group
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:48:24.587944+00:00
-- url     : https://prove2.me/theorems/cf52f7b2-3a46-5ad0-927f-90843c8e0c2d
-- title:
--   T: unit minor stable integral group
-- statement:
--   The T construction uses the unit minor stable integral group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitMinorStableIntegralGroupStatement.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitMinorStableIntegralGroupStatement.lean#L11-L14

import Mathlib
import Definitions.hex_f1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitMinorStableIntegralGroup
import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_08.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastColsVal
import Definitions.hex_41.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitMinorStableIntegralGroupStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip ValuativeRel
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unit_minor_stable_integral_group : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ)
    (E : GL (Fin n) k) (Y : Matrix (Fin n) (Fin d) k), E ∈ GlobalTheory.SplitWeil.KO k (Fin n) →
    Y ∈ GlobalTheory.FullRankCoinv.UnitMinor.unitMinorSet k n d → E.val * Y ∈ GlobalTheory.FullRankCoinv.UnitMinor.unitMinorSet k n d := by sorry
