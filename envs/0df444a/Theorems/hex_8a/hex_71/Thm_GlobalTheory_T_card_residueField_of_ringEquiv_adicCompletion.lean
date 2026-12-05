-- Prove2me | Theorems.hex_8a.hex_71.Thm_GlobalTheory_T_card_residueField_of_ringEquiv_adicCompletion
-- name    : GlobalTheory.T.card_residueField_of_ringEquiv_adicCompletion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:27:01.008775+00:00
-- url     : https://prove2.me/theorems/8a717fcd-9618-5dc4-842d-54cbce985f1d
-- title:
--   T: card residue Field of ring Equiv adic Completion
-- statement:
--   The T construction uses the card residue Field of ring Equiv adic Completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CardResidueFieldOfRingEquivAdicCompletionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CardResidueFieldOfRingEquivAdicCompletionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_33.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardResidueFieldOfRingEquivAdicCompletion
import Mathlib
import Definitions.hex_6a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardResidueFieldOfRingEquivAdicCompletionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_residueField_of_ringEquiv_adicCompletion : ∀ (F : Type) [Field F] [NumberField F] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (φ : k ≃+* v.adicCompletion F), (∀ a, Valued.v (φ a) ≤ 1 ↔ a ∈ 𝒪[k]) → Nat.card 𝓀[k] = Ideal.absNorm v.asIdeal := by sorry
