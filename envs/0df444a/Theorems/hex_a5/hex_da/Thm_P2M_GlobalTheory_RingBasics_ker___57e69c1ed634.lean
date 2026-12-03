-- Prove2me | Theorems.hex_a5.hex_da.Thm_P2M_GlobalTheory_RingBasics_ker___57e69c1ed634
-- name    : P2M_GlobalTheory_RingBasics_ker___57e69c1ed634
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:32:51.651196+00:00
-- url     : https://prove2.me/theorems/a5da546f-0d39-599f-9d2a-42f153866934
-- title:
--   P2 M Global Theory Ring Basics ker   57e69c1ed634: P2 M Global Theory Ring Basics ker   57e69c1ed634
-- statement:
--   The P2 M Global Theory Ring Basics ker   57e69c1ed634 construction uses the P2 M Global Theory Ring Basics ker   57e69c1ed634 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L74-L75

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_16.hex_91.Thm_P2M_FrobeniusKernel_Bridge_RingBasics_ker___3736530ab42f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.RingBasics
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_RingBasics_ker___57e69c1ed634 (g : Per.Gq p) : Per.kerP p ≤ Ideal.comap (Per.extP (Per.σA g)) (Per.kerP p) := by sorry

alias «GlobalTheory».«RingBasics».«ker_σ» := P2M_GlobalTheory_RingBasics_ker___57e69c1ed634
