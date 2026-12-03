-- Prove2me | Theorems.hex_c5.hex_2e.Thm_P2M_GlobalTheory_CrisMaps__B_algebraMap_0cae4a77f427
-- name    : P2M_GlobalTheory_CrisMaps__B_algebraMap_0cae4a77f427
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:34:02.051881+00:00
-- url     : https://prove2.me/theorems/c52edbb9-8bdd-5dae-bd66-b9405cb7dbd8
-- title:
--   P2 M Global Theory Cris Maps  B algebra Map 0cae4a77f427: P2 M Global Theory Cris Maps  B algebra Map 0cae4a77f427
-- statement:
--   The P2 M Global Theory Cris Maps  B algebra Map 0cae4a77f427 construction uses the P2 M Global Theory Cris Maps  B algebra Map 0cae4a77f427 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisMaps.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisMaps.lean#L40-L42

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Theorems.hex_13.hex_01.Thm_P2M_CrisFrobeniusAlgebraMap_Bridge_CrisMaps__B_algebraMap_5e6e05858b62

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CrisMaps
open Formalism
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_CrisMaps__B_algebraMap_0cae4a77f427 (g : Per.Gq l) (x : Per.Acris l) :
    Per.σB g (algebraMap (Per.Acris l) (Per.Bcris l) x) = algebraMap (Per.Acris l) (Per.Bcris l) (gal g x) := by sorry

alias «GlobalTheory».«CrisMaps».«σB_algebraMap» := P2M_GlobalTheory_CrisMaps__B_algebraMap_0cae4a77f427
