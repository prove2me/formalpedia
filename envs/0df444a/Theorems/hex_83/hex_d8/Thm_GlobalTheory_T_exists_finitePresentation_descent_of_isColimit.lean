-- Prove2me | Theorems.hex_83.hex_d8.Thm_GlobalTheory_T_exists_finitePresentation_descent_of_isColimit
-- name    : GlobalTheory.T.exists_finitePresentation_descent_of_isColimit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:50:13.468422+00:00
-- url     : https://prove2.me/theorems/83d8f607-8aec-5736-b199-c5955446cf28
-- title:
--   T: exists finite Presentation descent of is Colimit
-- statement:
--   The T construction uses the exists finite Presentation descent of is Colimit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinitePresentationModelOfIsColimitStatement.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinitePresentationModelOfIsColimitStatement.lean#L7-L13

import Mathlib
import Definitions.hex_a2.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePresentationModelOfIsColimit
import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePresentationModelOfIsColimitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finitePresentation_descent_of_isColimit : ∀ (J : Type) [SmallCategory J] [IsFiltered J] (F : J ⥤ CommRingCat.{0}) (c : Cocone F),
    IsColimit c → ∀ (D : Type) [CommRing D] [Algebra c.pt D], Algebra.FinitePresentation c.pt D →
    ∃ (j : J) (A : Type) (_ : CommRing A) (_ : Algebra (F.obj j) A)
      (_ : Algebra.FinitePresentation (F.obj j) A),
      letI : Algebra (F.obj j) c.pt := (c.ι.app j).hom.toAlgebra;
      Nonempty (c.pt ⊗[F.obj j] A ≃ₐ[c.pt] D) := by sorry
