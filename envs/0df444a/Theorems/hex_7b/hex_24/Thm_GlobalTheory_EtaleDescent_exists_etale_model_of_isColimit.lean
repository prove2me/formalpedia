-- Prove2me | Theorems.hex_7b.hex_24.Thm_GlobalTheory_EtaleDescent_exists_etale_model_of_isColimit
-- name    : GlobalTheory.EtaleDescent.exists_etale_model_of_isColimit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:55:21.256503+00:00
-- url     : https://prove2.me/theorems/7b2434ac-96de-4cfc-a057-024a3fc734c4
-- title:
--   Etale Descent: exists etale model of is Colimit
-- statement:
--   The Etale Descent construction uses the exists etale model of is Colimit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleModelOfIsColimit.lean#L8-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleModelOfIsColimit.lean#L8-L112

import Mathlib
import Definitions.hex_28.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleModelOfIsColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing CategoryTheory Limits
open GlobalTheory GlobalTheory.EtaleDescent
open TensorProduct

theorem GlobalTheory.EtaleDescent.exists_etale_model_of_isColimit :
    ∀ (J : Type) [SmallCategory J] [IsFiltered J] (D : J ⥤ CommRingCat.{0}) (c : Cocone D), IsColimit c → ∀ (A : Type) [CommRing A] [Algebra c.pt A] [Algebra.Etale c.pt A], ∃ (j : J), letI : Algebra (D.obj j) c.pt := (c.ι.app j).hom.toAlgebra; ∃ (Aj : Type) (_ : CommRing Aj) (_ : Algebra (D.obj j) Aj), Algebra.Etale (D.obj j) Aj ∧ Nonempty (TensorProduct (D.obj j) c.pt Aj ≃ₐ[c.pt] A) := by sorry
