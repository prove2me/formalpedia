-- Prove2me | Theorems.hex_7b.hex_86.Thm_GlobalTheory_KeyOriginBC_reduceLoc_locBC
-- name    : GlobalTheory.KeyOriginBC.reduceLoc_locBC
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:07:14.534373+00:00
-- url     : https://prove2.me/theorems/7b86cf8b-84a7-574b-b221-b1f1921e3e04
-- title:
--   Key Origin BC: reduce Loc loc BC
-- statement:
--   The Key Origin BC construction uses the reduce Loc loc BC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapMaximalIdealEqOrigin.lean#L518-L537
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapMaximalIdealEqOrigin.lean#L518-L537

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorFiniteProjectiveBaseChange
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginBC

theorem GlobalTheory.KeyOriginBC.reduceLoc_locBC {T O : Type} [CommRing T] [CommRing O] [IsLocalRing O] [Algebra T O] [Algebra T[X] O]
  [IsScalarTower T T[X] O]
  {A A₁ : Type} [CommRing A] [CommRing A₁] (f : A →+* A₁) (i : A →+* T) (i₁ : A₁ →+* T)
  (EA : Type) [CommRing EA] [Algebra A[X] EA] [Algebra A EA] [IsScalarTower A A[X] EA]
  (QA : Ideal EA) [QA.IsPrime] (jA : Localization.AtPrime QA →+* O)
  (hcomp : i₁.comp f = i)
  (hj : jA.comp (algebraMap A[X] (Localization.AtPrime QA)) =
      (algebraMap T[X] O).comp (Polynomial.mapRingHom i))
  (ρ : Localization.AtPrime QA →+* A)
  (hρA : ρ.comp (algebraMap A (Localization.AtPrime QA)) = RingHom.id A)
  (hρX : ρ (algebraMap A[X] (Localization.AtPrime QA) Polynomial.X) = 0)
  (hunit : ∀ y : (ideal₁ f i i₁ EA QA jA hcomp hj).primeCompl, IsUnit (reduce f EA QA ρ hρA hρX y)) :
    (reduceLoc f i i₁ EA QA jA hcomp hj ρ hρA hρX hunit).comp (locBC f i i₁ EA QA jA hcomp hj) =
      f.comp ρ := by sorry
