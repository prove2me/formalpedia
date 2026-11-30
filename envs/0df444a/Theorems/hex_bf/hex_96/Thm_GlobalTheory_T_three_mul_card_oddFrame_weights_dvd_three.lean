-- Prove2me | Theorems.hex_bf.hex_96.Thm_GlobalTheory_T_three_mul_card_oddFrame_weights_dvd_three
-- name    : GlobalTheory.T.three_mul_card_oddFrame_weights_dvd_three
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:38:25.454335+00:00
-- url     : https://prove2.me/theorems/bf96f5c9-6b8d-4e65-a023-0bf2f85c3f5a
-- title:
--   T: three mul card odd Frame weights dvd three
-- statement:
--   The T construction uses the three mul card odd Frame weights dvd three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThreeMulCardOddFrameWeightsDvdThreeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThreeMulCardOddFrameWeightsDvdThreeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_42.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeMulCardOddFrameWeightsDvdThree
import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_33.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeMulCardOddFrameWeightsDvdThreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.three_mul_card_oddFrame_weights_dvd_three : ∀ (N : ℕ) (Γ : Subgroup SL(2, ℤ)) (r : ℕ) (s : Fin r → SL(2, ℤ)) (w : Fin r → ℤ) (F : Fin r → ℍ → ℂ), 5 ≤ N → Γ ≤ CongruenceSubgroup.Gamma1 N → IsReps Γ s → (∀ j, Odd (w j) ∧ IsMF Γ (w j) (F j)) → (evM s w F ρ).det ≠ 0 → 3 * (Finset.univ.filter fun j => (3 : ℤ) ∣ w j).card = r := by sorry
