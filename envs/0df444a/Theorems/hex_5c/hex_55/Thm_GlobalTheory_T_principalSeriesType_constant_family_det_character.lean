-- Prove2me | Theorems.hex_5c.hex_55.Thm_GlobalTheory_T_principalSeriesType_constant_family_det_character
-- name    : GlobalTheory.T.principalSeriesType_constant_family_det_character
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:35:29.553458+00:00
-- url     : https://prove2.me/theorems/5c555573-3b0e-4743-8e73-deed14854f3f
-- title:
--   T: principal Series Type constant family det character
-- statement:
--   The T construction uses the principal Series Type constant family det character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeConstantFamilyDetCharacterStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrincipalSeriesTypeConstantFamilyDetCharacterStatement.lean#L6-L7

import Mathlib
import Definitions.hex_65.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeConstantFamilyDetCharacter
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeConstantFamilyDetCharacterStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.principalSeriesType_constant_family_det_character : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (χ : kˣ →* ℂˣ), grp (fun _ : Fin n => χ) = (KO k (Fin n) : Set (GL (Fin n) k)) ∧ ∀ g ∈ KO k (Fin n), theta (fun _ : Fin n => χ) g = (detChar (Fin n) χ g : ℂ) := by sorry
