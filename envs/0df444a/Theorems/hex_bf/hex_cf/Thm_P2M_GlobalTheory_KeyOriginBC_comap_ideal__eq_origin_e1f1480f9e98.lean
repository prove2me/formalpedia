-- Prove2me | Theorems.hex_bf.hex_cf.Thm_P2M_GlobalTheory_KeyOriginBC_comap_ideal__eq_origin_e1f1480f9e98
-- name    : P2M_GlobalTheory_KeyOriginBC_comap_ideal__eq_origin_e1f1480f9e98
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:14:23.294486+00:00
-- url     : https://prove2.me/theorems/bfcf4cf4-6af4-5d81-8562-d4ebde008405
-- title:
--   P2 M Global Theory Key Origin BC comap ideal  eq origin e1f1480f9e98: P2 M Global Theory Key Origin BC comap ideal  eq origin e1f1480f9e98
-- statement:
--   The P2 M Global Theory Key Origin BC comap ideal  eq origin e1f1480f9e98 construction uses the P2 M Global Theory Key Origin BC comap ideal  eq origin e1f1480f9e98 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapMaximalIdealEqOrigin.lean#L437-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapMaximalIdealEqOrigin.lean#L437-L464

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

theorem P2M_GlobalTheory_KeyOriginBC_comap_ideal__eq_origin_e1f1480f9e98 {T O : Type} [CommRing T] [IsLocalRing T] [CommRing O] [IsLocalRing O] [Algebra T O] [Algebra T[X] O]
  [IsScalarTower T T[X] O]
  {A A₁ : Type} [CommRing A] [CommRing A₁] [IsLocalRing A₁] (f : A →+* A₁) (i : A →+* T) (i₁ : A₁ →+* T)
  (EA : Type) [CommRing EA] [Algebra A[X] EA]
  (QA : Ideal EA) [QA.IsPrime] (jA : Localization.AtPrime QA →+* O)
  (hcomp : i₁.comp f = i)
  (hj : jA.comp (algebraMap A[X] (Localization.AtPrime QA)) =
      (algebraMap T[X] O).comp (Polynomial.mapRingHom i))
  (hmax : (maximalIdeal O).comap (algebraMap T[X] O) = GlobalTheory.KeyOriginCut.originIdeal T)
  (hloc₁ : IsLocalHom i₁) :
    (ideal₁ f i i₁ EA QA jA hcomp hj).comap (algebraMap A₁[X] (Ext f EA)) =
      GlobalTheory.KeyOriginCut.originIdeal A₁ := by sorry

alias «GlobalTheory».«KeyOriginBC».«comap_ideal₁_eq_origin» := P2M_GlobalTheory_KeyOriginBC_comap_ideal__eq_origin_e1f1480f9e98
