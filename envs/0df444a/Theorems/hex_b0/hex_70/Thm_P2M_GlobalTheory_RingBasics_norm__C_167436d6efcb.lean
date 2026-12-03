-- Prove2me | Theorems.hex_b0.hex_70.Thm_P2M_GlobalTheory_RingBasics_norm__C_167436d6efcb
-- name    : P2M_GlobalTheory_RingBasics_norm__C_167436d6efcb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:30:33.830764+00:00
-- url     : https://prove2.me/theorems/b070e7cf-ed60-55d8-9168-3e7b2200d957
-- title:
--   P2 M Global Theory Ring Basics norm  C 167436d6efcb: P2 M Global Theory Ring Basics norm  C 167436d6efcb
-- statement:
--   The P2 M Global Theory Ring Basics norm  C 167436d6efcb construction uses the P2 M Global Theory Ring Basics norm  C 167436d6efcb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L39-L40

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_b2.hex_45.Thm_P2M_NormGaloisComplex_Bridge_RingBasics_norm__C_83b385740da8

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

theorem P2M_GlobalTheory_RingBasics_norm__C_167436d6efcb (g : Per.Gq p) (x : ℂ_[p]) : ‖Per.σC g x‖ = ‖x‖ := by sorry

alias «GlobalTheory».«RingBasics».«norm_σC» := P2M_GlobalTheory_RingBasics_norm__C_167436d6efcb
