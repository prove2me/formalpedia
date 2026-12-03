-- Prove2me | Theorems.hex_4d.hex_d9.Thm_P2M_GlobalTheory_RingBasics_untilt__F_197214acba2d
-- name    : P2M_GlobalTheory_RingBasics_untilt__F_197214acba2d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:33:39.873347+00:00
-- url     : https://prove2.me/theorems/4dd91d1a-ac5d-554d-874d-038f30567ed0
-- title:
--   P2 M Global Theory Ring Basics untilt  F 197214acba2d: P2 M Global Theory Ring Basics untilt  F 197214acba2d
-- statement:
--   The P2 M Global Theory Ring Basics untilt  F 197214acba2d construction uses the P2 M Global Theory Ring Basics untilt  F 197214acba2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L54-L55

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_34.hex_66.Thm_P2M_UntiltFrobenius_Bridge_RingBasics_untilt__F_07f434e6601c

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

theorem P2M_GlobalTheory_RingBasics_untilt__F_197214acba2d (g : Per.Gq p) (x : Per.Fl p) : (Per.σF g x).untilt = Per.σO g x.untilt := by sorry

alias «GlobalTheory».«RingBasics».«untilt_σF» := P2M_GlobalTheory_RingBasics_untilt__F_197214acba2d
