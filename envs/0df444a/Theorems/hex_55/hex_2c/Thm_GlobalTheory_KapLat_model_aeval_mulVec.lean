-- Prove2me | Theorems.hex_55.hex_2c.Thm_GlobalTheory_KapLat_model_aeval_mulVec
-- name    : GlobalTheory.KapLat.model_aeval_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:26:05.401969+00:00
-- url     : https://prove2.me/theorems/552cb9a7-58a2-5e0e-a7cf-fa01af0fc7cc
-- title:
--   Kap Lat: model aeval mul Vec
-- statement:
--   The Kap Lat construction uses the model aeval mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceKernelSignEqEtaGramDet.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceKernelSignEqEtaGramDet.lean#L14-L30

import Mathlib
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRelEquiv
import Definitions.hex_ef.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedQuadraticNormsTraceUniformizerFacts
import Definitions.hex_95.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramMatrixTraceFormBasisChange
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceKernelSignEqEtaGramDet
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.KapLat
open GlobalTheory.UnitLemma

theorem GlobalTheory.KapLat.model_aeval_mulVec {K : UQ} {L : Type} [Field L] (e : K.E ≃+* L) {B : InvAlg K} {n : ℕ}
    (ψ : B.A ≃+ (Fin n → L)) (hs : ∀ (c : K.E) (y : B.A), ψ (c • y) = e c • ψ y) (u : B.A)
    (g : Matrix (Fin n) (Fin n) L) (hu : ∀ y, ψ (u * y) = g *ᵥ ψ y) (p : K.E[X]) (y : B.A) :
    ψ (aeval u p * y) = aeval g (p.map (e : K.E →+* L)) *ᵥ ψ y := by sorry
