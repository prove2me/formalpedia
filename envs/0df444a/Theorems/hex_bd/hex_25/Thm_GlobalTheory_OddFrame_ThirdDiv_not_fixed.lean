-- Prove2me | Theorems.hex_bd.hex_25.Thm_GlobalTheory_OddFrame_ThirdDiv_not_fixed
-- name    : GlobalTheory.OddFrame.ThirdDiv.not_fixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:45:33.455168+00:00
-- url     : https://prove2.me/theorems/bd25fe89-3c89-4085-817b-9ab1907e93f8
-- title:
--   Third Div: not fixed
-- statement:
--   The Third Div construction uses the not fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThreeMulCardOddFrameWeightsDvdThree.lean#L50-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThreeMulCardOddFrameWeightsDvdThree.lean#L50-L72

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_42.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeMulCardOddFrameWeightsDvdThree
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
open GlobalTheory GlobalTheory.OddFrame GlobalTheory.OddFrame.ThirdDiv

theorem GlobalTheory.OddFrame.ThirdDiv.not_fixed {N : ℕ} (hN : 5 ≤ N) {γ x : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma1 N) :
    ¬ (x * uEl = γ * x ∨ x * uEl = -(γ * x)) := by sorry
