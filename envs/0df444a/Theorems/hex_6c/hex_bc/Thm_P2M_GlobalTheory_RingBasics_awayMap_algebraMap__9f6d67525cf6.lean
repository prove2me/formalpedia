-- Prove2me | Theorems.hex_6c.hex_bc.Thm_P2M_GlobalTheory_RingBasics_awayMap_algebraMap__9f6d67525cf6
-- name    : P2M_GlobalTheory_RingBasics_awayMap_algebraMap__9f6d67525cf6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:31:27.435999+00:00
-- url     : https://prove2.me/theorems/6cbc476a-4ad7-59c3-a601-6b06a5b4fc4d
-- title:
--   P2 M Global Theory Ring Basics away Map algebra Map  9f6d67525cf6: P2 M Global Theory Ring Basics away Map algebra Map  9f6d67525cf6
-- statement:
--   The P2 M Global Theory Ring Basics away Map algebra Map  9f6d67525cf6 construction uses the P2 M Global Theory Ring Basics away Map algebra Map  9f6d67525cf6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L66-L68

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_9a.hex_71.Thm_P2M_ExtensionAlgebra_Bridge_RingBasics_awayMap_algebraMap__a1e7f1bd96bd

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

theorem P2M_GlobalTheory_RingBasics_awayMap_algebraMap__9f6d67525cf6 (f : Per.Ainf p →+* Per.Ainf p) (x : Per.Ainf p) :
    Per.extP f (algebraMap (Per.Ainf p) (Per.AinfP p) x) = algebraMap (Per.Ainf p) (Per.AinfP p) (f x) := by sorry

alias «GlobalTheory».«RingBasics».«awayMap_algebraMap₂» := P2M_GlobalTheory_RingBasics_awayMap_algebraMap__9f6d67525cf6
