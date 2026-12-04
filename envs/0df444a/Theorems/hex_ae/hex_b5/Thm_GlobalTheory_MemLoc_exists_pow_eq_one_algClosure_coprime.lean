-- Prove2me | Theorems.hex_ae.hex_b5.Thm_GlobalTheory_MemLoc_exists_pow_eq_one_algClosure_coprime
-- name    : GlobalTheory.MemLoc.exists_pow_eq_one_algClosure_coprime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:46:16.409682+00:00
-- url     : https://prove2.me/theorems/aeb5d5be-6cfe-5a9f-8e78-19c9c5128da1
-- title:
--   Mem Loc: exists pow eq one alg Closure coprime
-- statement:
--   The Mem Loc construction uses the exists pow eq one alg Closure coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUnramifiedPeriodAinfUnit.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUnramifiedPeriodAinfUnit.lean#L12-L32

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyClosureHomTiltFieldStatement
import Definitions.hex_93.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltGaloisActionRootOfUnityCoprimeStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_ea.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedPeriodAinfUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc

theorem GlobalTheory.MemLoc.exists_pow_eq_one_algClosure_coprime (l : ℕ) [Fact l.Prime] (a : AlgebraicClosure (ZMod l))
    (ha : a ≠ 0) : ∃ m : ℕ, 0 < m ∧ ¬ l ∣ m ∧ a ^ m = 1 := by sorry
