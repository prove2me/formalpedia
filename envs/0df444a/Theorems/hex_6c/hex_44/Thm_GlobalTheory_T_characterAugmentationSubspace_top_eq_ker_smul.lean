-- Prove2me | Theorems.hex_6c.hex_44.Thm_GlobalTheory_T_characterAugmentationSubspace_top_eq_ker_smul
-- name    : GlobalTheory.T.characterAugmentationSubspace_top_eq_ker_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:02:10.938131+00:00
-- url     : https://prove2.me/theorems/6c44f6d3-75ca-5bcc-9185-027b7adbb9ae
-- title:
--   T: character Augmentation Subspace top eq ker smul
-- statement:
--   The T construction uses the character Augmentation Subspace top eq ker smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterAugmentationSubspaceTopEqKerSmulStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterAugmentationSubspaceTopEqKerSmulStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ab.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAugmentationSubspaceTopEqKerSmul
import Mathlib
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAugmentationSubspaceTopEqKerSmulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
universe u
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.characterAugmentationSubspace_top_eq_ker_smul : ∀ (k : Type) [Field k] (C : Type) [CommRing C] (H : Type u) [AddCommGroup H] [Module k H] (σ : C →+* Module.End k H) (χ : C →+* k), letI : Module (k ⊗[ℤ] C) H := Module.compHom H (Algebra.TensorProduct.lift (Algebra.ofId k (Module.End k H)) σ.toIntAlgHom (fun _ _ => Algebra.commutes _ _)).toRingHom; ∀ x : H, x ∈ GlobalTheory.HTRho.mSub σ χ ⊤ ↔ x ∈ (RingHom.ker (Algebra.TensorProduct.lift (Algebra.ofId k k) χ.toIntAlgHom (fun _ _ => Commute.all _ _) : k ⊗[ℤ] C →ₐ[k] k) • ⊤ : Submodule (k ⊗[ℤ] C) H) := by sorry
