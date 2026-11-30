-- Prove2me | Theorems.hex_6d.hex_bf.Thm_GlobalTheory_WeilM_SplitModel_exists_three
-- name    : GlobalTheory.WeilM.SplitModel.exists_three
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:10:45.81714+00:00
-- url     : https://prove2.me/theorems/6dbfd6d1-273e-519d-bad5-4b67d5e72919
-- title:
--   Split Model: exists three
-- statement:
--   The Split Model construction uses the exists three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L384-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L384-L389

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal Classical
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SplitModel

theorem GlobalTheory.WeilM.SplitModel.exists_three : ∃ (_ : Invertible (2 : ZMod 3)) (ψ : AddChar (ZMod 3) ℂ) (χ : (ZMod 3 × ZMod 3)ˣ →* Circle),
    ψ ≠ 1 ∧ ResEtaPow (R := ZMod 3) (E := ZMod 3 × ZMod 3) ⊥ χ 1 := by sorry
