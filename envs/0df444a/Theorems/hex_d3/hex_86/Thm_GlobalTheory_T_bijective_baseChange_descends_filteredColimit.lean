-- Prove2me | Theorems.hex_d3.hex_86.Thm_GlobalTheory_T_bijective_baseChange_descends_filteredColimit
-- name    : GlobalTheory.T.bijective_baseChange_descends_filteredColimit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:37:37.114515+00:00
-- url     : https://prove2.me/theorems/d38671d4-1a1b-51fc-a36c-0b27564c8b6d
-- title:
--   T: bijective base Change descends filtered Colimit
-- statement:
--   The T construction uses the bijective base Change descends filtered Colimit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveBaseChangeDescendsFilteredColimitStatement.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveBaseChangeDescendsFilteredColimitStatement.lean#L7-L16

import Mathlib
import Definitions.hex_d7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveBaseChangeDescendsFilteredColimit
import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_5b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveBaseChangeDescendsFilteredColimitStatement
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

theorem GlobalTheory.T.bijective_baseChange_descends_filteredColimit : ∀ (J : Type) [SmallCategory J] [IsFiltered J] (F : J ⥤ CommRingCat.{0}) (c : Cocone F),
    IsColimit c → ∀ (j : J) (R S : Type) [CommRing R] [CommRing S]
    [Algebra (F.obj j) R] [Algebra (F.obj j) S] [Algebra.FinitePresentation (F.obj j) R]
    [Algebra.FinitePresentation (F.obj j) S] (φ : R →ₐ[F.obj j] S), φ.toRingHom.Finite →
    (letI : Algebra (F.obj j) c.pt := (c.ι.app j).hom.toAlgebra;
      Function.Bijective (Algebra.TensorProduct.map (AlgHom.id c.pt c.pt) φ)) →
    ∃ (k₀ : J) (f₀ : j ⟶ k₀), ∀ (k : J) (f : k₀ ⟶ k),
      letI : Algebra (F.obj j) (F.obj k) := (F.map (f₀ ≫ f)).hom.toAlgebra;
      Function.Bijective (Algebra.TensorProduct.map (AlgHom.id (F.obj k) (F.obj k)) φ) := by sorry
