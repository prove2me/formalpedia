-- Prove2me | Theorems.hex_ce.hex_df.Thm_GlobalTheory_VolBr_isBallFam_mono_neg_add
-- name    : GlobalTheory.VolBr.isBallFam_mono_neg_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:45:51.335802+00:00
-- url     : https://prove2.me/theorems/cedfdd61-accb-55e5-9e19-6a64100535e2
-- title:
--   Vol Br: is Ball Fam mono neg add
-- statement:
--   The Vol Br construction uses the is Ball Fam mono neg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBallFamMonoNegAdd.lean#L6-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBallFamMonoNegAdd.lean#L6-L21

import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_f5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBallFamMonoNegAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.VolBr
open GlobalTheory GlobalTheory.VolBr

theorem GlobalTheory.VolBr.isBallFam_mono_neg_add :
    ∀ (G : Type) [AddCommGroup G] (Λ : AddSubgroup G) (B : ℝ → Set G), IsBallFam Λ B →
      (∀ r r', r ≤ r' → B r ⊆ B r') ∧ (∀ r x, x ∈ B r → -x ∈ B r) ∧
        (∀ r r' x y, x ∈ B r → y ∈ B r' → x + y ∈ B (r + r')) := by sorry
