-- Prove2me | Theorems.hex_6f.hex_99.Thm_GlobalTheory_KeyOriginBC_reduceLoc_sub_locMap_mem
-- name    : GlobalTheory.KeyOriginBC.reduceLoc_sub_locMap_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:13:52.660133+00:00
-- url     : https://prove2.me/theorems/6f994f20-728e-521b-83e2-1c5bee77b181
-- title:
--   Key Origin BC: reduce Loc sub loc Map mem
-- statement:
--   The Key Origin BC construction uses the reduce Loc sub loc Map mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapMaximalIdealEqOrigin.lean#L469-L496
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapMaximalIdealEqOrigin.lean#L469-L496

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

theorem GlobalTheory.KeyOriginBC.reduceLoc_sub_locMap_mem {T O : Type} [CommRing T] [CommRing O] [IsLocalRing O] [Algebra T O] [Algebra T[X] O]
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
  (hunit : ∀ y : (ideal₁ f i i₁ EA QA jA hcomp hj).primeCompl, IsUnit (reduce f EA QA ρ hρA hρX y))
  (hcong : ∀ z : Ext f EA, algebraMap T O (i₁ (reduce f EA QA ρ hρA hρX z)) -
      glue f i i₁ EA QA jA hcomp hj z ∈ Ideal.span {algebraMap T[X] O Polynomial.X}) :
    ∀ x : Loc₁ f i i₁ EA QA jA hcomp hj,
      algebraMap T O (i₁ (reduceLoc f i i₁ EA QA jA hcomp hj ρ hρA hρX hunit x)) -
        locMap f i i₁ EA QA jA hcomp hj x ∈ Ideal.span {algebraMap T[X] O Polynomial.X} := by sorry
