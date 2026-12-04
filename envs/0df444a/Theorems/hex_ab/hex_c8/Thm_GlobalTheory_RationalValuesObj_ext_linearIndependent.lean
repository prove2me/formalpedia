-- Prove2me | Theorems.hex_ab.hex_c8.Thm_GlobalTheory_RationalValuesObj_ext_linearIndependent
-- name    : GlobalTheory.RationalValuesObj.ext_linearIndependent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:00:21.922607+00:00
-- url     : https://prove2.me/theorems/abc8b3bf-5c95-50f1-8bf8-95fe8bf0e92c
-- title:
--   Rational Values Obj: ext linear Independent
-- statement:
--   The Rational Values Obj construction uses the ext linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExtLinearIndependent.lean#L38-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExtLinearIndependent.lean#L38-L49

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_41.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoeffExtRationalFormsValuesField
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtLinearIndependent
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.RationalFormValues (IsCoefExt RationalValues RationalValuesAt ValuesIn)
open GlobalTheory.Proof.PlaceExtensionValues
open GlobalTheory GlobalTheory.RationalValuesObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K K' : Type} [Field K] [Field K'] {σ : K →+* ℂ} {σ' : K' →+* ℂ} {ι : K →+* K'}
  {I : Type} [Fintype I] {n : ℕ} {lam : I → DomWeight n} {W : Type} [AddCommGroup W] [Module ℂ W]
  {c₀ : VV K lam →ₛₗ[σ] W} {c' c'' : VV K' lam →ₛₗ[σ'] W}

theorem GlobalTheory.RationalValuesObj.ext_linearIndependent (h : IsCoefExt ι lam c₀ c') (hli : LinearIndependent ℂ fun j => c₀ (bVV K lam j)) :
    LinearIndependent ℂ fun j => c' (bVV K' lam j) := by sorry
