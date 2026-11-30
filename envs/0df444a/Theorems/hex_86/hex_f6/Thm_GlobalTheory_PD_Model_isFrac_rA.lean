-- Prove2me | Theorems.hex_86.hex_f6.Thm_GlobalTheory_PD_Model_isFrac_rA
-- name    : GlobalTheory.PD.Model.isFrac_rA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:49:52.809366+00:00
-- url     : https://prove2.me/theorems/86f60f89-624b-5353-b73f-2e790bd6f3f4
-- title:
--   Model: is Frac r A
-- statement:
--   The Model construction uses the is Frac r A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFracOfAdjoinEqTop.lean#L206-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFracOfAdjoinEqTop.lean#L206-L208

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFracOfAdjoinEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.Model
open GlobalTheory.PD
variable (k : Type) [Field k] (d : ℕ)
variable (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] {d : ℕ} (x : Fin (d + 1) → F)

theorem GlobalTheory.PD.Model.isFrac_rA (hP : IsPd k x) (i : Fin (d + 1)) : IsFractionRing (rA k x {i}) F := by sorry
