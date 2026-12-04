-- Prove2me | Theorems.hex_86.hex_1a.Thm_GlobalTheory_CompanionTheory_RswNoFrame_map_baseConj
-- name    : GlobalTheory.CompanionTheory.RswNoFrame.map_baseConj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:32:16.534358+00:00
-- url     : https://prove2.me/theorems/861adb36-a14c-5d8e-bcc8-eddcdf26d93d
-- title:
--   Rsw No Frame: map base Conj
-- statement:
--   The Rsw No Frame construction uses the map base Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L290-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean#L290-L298

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsGlIsometryCompEqOfNondegenerate
import Definitions.hex_d4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongrOverOfFrame
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswNoFrame
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) (A : Type*) [CommRing A] [Algebra F A]

theorem GlobalTheory.CompanionTheory.RswNoFrame.map_baseConj {A' : Type*} [CommRing A'] [Algebra F A'] (s : E →ₐ[F] E) (hs : ∀ x, s x = σ x)
    (ev : A' →ₐ[F] A) (x : A' ⊗[F] E) :
    (Algebra.TensorProduct.map ev (AlgHom.id F E)).toRingHom
        ((Algebra.TensorProduct.map (AlgHom.id F A') s).toRingHom x) =
      (GlobalTheory.HermGlobal.baseConj σ A).toRingHom ((Algebra.TensorProduct.map ev (AlgHom.id F E)).toRingHom x) := by sorry
