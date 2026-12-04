-- Prove2me | Theorems.hex_4a.hex_b8.Thm_GlobalTheory_CuspFormLin_isAutForm_smul_add
-- name    : GlobalTheory.CuspFormLin.isAutForm_smul_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:02:20.442914+00:00
-- url     : https://prove2.me/theorems/4ab849c6-f220-5bb2-956c-a0dc5eeb6860
-- title:
--   Cusp Form Lin: is Aut Form smul add
-- statement:
--   The Cusp Form Lin construction uses the is Aut Form smul add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormLinearCombination.lean#L28-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormLinearCombination.lean#L28-L60

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_d2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormLinearCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspFormLin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {d : ℕ}

theorem GlobalTheory.CuspFormLin.isAutForm_smul_add (c : ℂ) {φ ψ : Sm E d} (h : IsAutForm φ) (h' : IsAutForm ψ) :
    IsAutForm (c • φ + ψ) := by sorry
