-- Prove2me | Theorems.hex_b4.hex_b6.Thm_GlobalTheory_addChar_norm_eq_one
-- name    : GlobalTheory.addChar_norm_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:12:46.3272+00:00
-- url     : https://prove2.me/theorems/b4b6477b-78ce-5775-9564-8bd50a36d8ec
-- title:
--   Global Theory: add Char norm eq one
-- statement:
--   The Global Theory construction uses the add Char norm eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCharacterUnitary.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCharacterUnitary.lean#L35-L38

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_03.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
open GlobalTheory

theorem GlobalTheory.addChar_norm_eq_one : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k]
    (ψ0 : AddChar k ℂ), Continuous ψ0 → ∀ x : k, ‖ψ0 x‖ = 1 := by sorry
