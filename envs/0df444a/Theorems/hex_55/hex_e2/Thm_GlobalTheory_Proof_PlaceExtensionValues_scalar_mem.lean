-- Prove2me | Theorems.hex_55.hex_e2.Thm_GlobalTheory_Proof_PlaceExtensionValues_scalar_mem
-- name    : GlobalTheory.Proof.PlaceExtensionValues.scalar_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:39:55.784646+00:00
-- url     : https://prove2.me/theorems/55e22e7a-54f4-5738-b9f4-4e6e78ea4bf3
-- title:
--   Place Extension Values: scalar mem
-- statement:
--   The Place Extension Values construction uses the scalar mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PlaceExtensionValues.lean#L48-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PlaceExtensionValues.lean#L48-L73

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_ee.hex_63.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RationalFormValues
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.RationalFormValues
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.PlaceExtensionValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K K' : Type} [Field K] [Field K'] {σ : K →+* ℂ} {σ' : K' →+* ℂ} {ι : K →+* K'}
  {I : Type} [Fintype I] {n : ℕ} {lam : I → DomWeight n} {W : Type} [AddCommGroup W] [Module ℂ W]
  {c₀ : VV K lam →ₛₗ[σ] W} {c' : VV K' lam →ₛₗ[σ'] W}

theorem GlobalTheory.Proof.PlaceExtensionValues.scalar_mem (hσ : σ'.comp ι = σ) (hE : IsCoefExt ι lam c₀ c')
    (hli : LinearIndependent ℂ fun j => c₀ (bVV K lam j)) {z : ℂ} {u v : VV K' lam} (hv : c' v ≠ 0) (h : c' u = z • c' v) :
    ∃ a : K', σ' a = z := by sorry
