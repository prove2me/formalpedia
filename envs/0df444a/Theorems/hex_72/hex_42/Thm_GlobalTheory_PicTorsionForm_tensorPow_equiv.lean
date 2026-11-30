-- Prove2me | Theorems.hex_72.hex_42.Thm_GlobalTheory_PicTorsionForm_tensorPow_equiv
-- name    : GlobalTheory.PicTorsionForm.tensorPow_equiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:11.656929+00:00
-- url     : https://prove2.me/theorems/7242e464-2ba2-4aaa-b5e9-0a7a80a48d93
-- title:
--   Pic Torsion Form: tensor Pow equiv
-- statement:
--   The Pic Torsion Form construction uses the tensor Pow equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMultilinearFormOfPicTorsion.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMultilinearFormOfPicTorsion.lean#L31-L44

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_56.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMultilinearFormOfPicTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PicTorsionForm
open CommRing Module
variable {B : Type} [CommRing B]

theorem GlobalTheory.PicTorsionForm.tensorPow_equiv (c : Pic B) (n : ℕ) :
    Nonempty (Pic.AsModule (c ^ n) ≃ₗ[B] ⨂[B] _ : Fin n, Pic.AsModule c) := by sorry
