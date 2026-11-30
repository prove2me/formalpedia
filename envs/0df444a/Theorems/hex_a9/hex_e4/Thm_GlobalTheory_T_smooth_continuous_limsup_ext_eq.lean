-- Prove2me | Theorems.hex_a9.hex_e4.Thm_GlobalTheory_T_smooth_continuous_limsup_ext_eq
-- name    : GlobalTheory.T.smooth_continuous_limsup_ext_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:31:10.582316+00:00
-- url     : https://prove2.me/theorems/a9e43f75-407f-48c9-a273-c8b0730d919c
-- title:
--   T: smooth continuous limsup ext eq
-- statement:
--   The T construction uses the smooth continuous limsup ext eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothContinuousLimsupExtEqStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothContinuousLimsupExtEqStatement.lean#L11-L12

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothContinuousLimsupExtEq
import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_e7.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothContinuousLimsupExtEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smooth_continuous_limsup_ext_eq : ∀ (D : ℕ) (Y : Type) [TopologicalSpace Y] (A : ReciprocityTheory.AnForm.M.FinHolAtlas D Y) (S : Set Y) (u : Y → ℝ), IsOpen S → A.SmoothOn S u → ContinuousOn u S ∧ ∀ y ∈ S, GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.limsupExt S u y = u y := by sorry
