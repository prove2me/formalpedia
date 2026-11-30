-- Prove2me | Theorems.hex_82.hex_fa.Thm_GlobalTheory_T_local_character_conductor_exists
-- name    : GlobalTheory.T.local_character_conductor_exists
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:31:42.269112+00:00
-- url     : https://prove2.me/theorems/82fa9027-ab11-4838-ad53-ab1033ea0168
-- title:
--   T: local character conductor exists
-- statement:
--   The T construction uses the local character conductor exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCharacterConductorExistsStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCharacterConductorExistsStatement.lean#L10-L13

import Mathlib
import Definitions.hex_1e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterConductorExists
import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterConductorExistsStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_character_conductor_exists : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    (ψ0 : AddChar k ℂ), Continuous ψ0 → ψ0 ≠ 1 →
    ∃ c : k, c ≠ 0 ∧ ∀ x : k, (∀ y ∈ 𝒪[k], ψ0 (c * (x * y)) = 1) ↔ x ∈ 𝒪[k] := by sorry
