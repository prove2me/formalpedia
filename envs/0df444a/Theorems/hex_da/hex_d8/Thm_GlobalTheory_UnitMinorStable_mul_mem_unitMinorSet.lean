-- Prove2me | Theorems.hex_da.hex_d8.Thm_GlobalTheory_UnitMinorStable_mul_mem_unitMinorSet
-- name    : GlobalTheory.UnitMinorStable.mul_mem_unitMinorSet
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:16:15.400693+00:00
-- url     : https://prove2.me/theorems/dad85e18-8095-57aa-a1eb-03dbbbfc2268
-- title:
--   Unit Minor Stable: mul mem unit Minor Set
-- statement:
--   The Unit Minor Stable construction uses the mul mem unit Minor Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitMinorStableIntegralGroup.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitMinorStableIntegralGroup.lean#L11-L24

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_08.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastColsVal
import Definitions.hex_f1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitMinorStableIntegralGroup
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
open GlobalTheory GlobalTheory.UnitMinorStable

theorem GlobalTheory.UnitMinorStable.mul_mem_unitMinorSet : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ)
    (E : GL (Fin n) k) (Y : Matrix (Fin n) (Fin d) k), E ∈ GlobalTheory.SplitWeil.KO k (Fin n) →
    Y ∈ GlobalTheory.FullRankCoinv.UnitMinor.unitMinorSet k n d → E.val * Y ∈ GlobalTheory.FullRankCoinv.UnitMinor.unitMinorSet k n d := by sorry
