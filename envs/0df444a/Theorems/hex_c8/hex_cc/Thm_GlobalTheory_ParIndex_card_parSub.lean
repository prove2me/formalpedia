-- Prove2me | Theorems.hex_c8.hex_cc.Thm_GlobalTheory_ParIndex_card_parSub
-- name    : GlobalTheory.ParIndex.card_parSub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:13:51.675557+00:00
-- url     : https://prove2.me/theorems/c8ccca08-5834-5377-8430-1abf1ae07808
-- title:
--   Par Index: card par Sub
-- statement:
--   The Par Index construction uses the card par Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardBlockUpperTriangularSubgroupOfTopBlock.lean#L106-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardBlockUpperTriangularSubgroupOfTopBlock.lean#L106-L111

import Mathlib
import Definitions.hex_c5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockPartitionOfEqTwoBlock
import Definitions.hex_2d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardBlockUpperTriangularSubgroupOfTopBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.DIV
open GlobalTheory GlobalTheory.ParIndex
variable {κ : Type} [Field κ] {r t : ℕ}

theorem GlobalTheory.ParIndex.card_parSub : ∀ (κ : Type) [Field κ] [Finite κ] (n r t : ℕ) (hr : r ≤ n), n = r + t →
    ∀ H : Subgroup (GL (Fin r) κ),
      Nat.card (GlobalTheory.ParIndex.parSub hr H) = Nat.card H * Nat.card (GL (Fin t) κ) * Nat.card κ ^ (r * t) := by sorry
