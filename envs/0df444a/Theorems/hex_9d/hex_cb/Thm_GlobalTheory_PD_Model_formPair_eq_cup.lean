-- Prove2me | Theorems.hex_9d.hex_cb.Thm_GlobalTheory_PD_Model_formPair_eq_cup
-- name    : GlobalTheory.PD.Model.formPair_eq_cup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:53:59.519482+00:00
-- url     : https://prove2.me/theorems/9dcb89f8-434f-5832-b22d-17f8ea7bdef5
-- title:
--   Model: form Pair eq cup
-- statement:
--   The Model construction uses the form Pair eq cup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFracOfAdjoinEqTop.lean#L279-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFracOfAdjoinEqTop.lean#L279-L282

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

theorem GlobalTheory.PD.Model.formPair_eq_cup {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [LinearOrder ι] [Fintype ι]
    (t : GlobalTheory.CechDR.DR k K →ₗ[k] k) (a b : Finset ι → GlobalTheory.CechDR.DR k K) :
    formPair k t a b = t (cup (sg k K) a b Finset.univ) := by sorry
