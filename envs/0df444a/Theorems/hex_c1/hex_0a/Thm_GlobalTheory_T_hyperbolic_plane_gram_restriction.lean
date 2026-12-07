-- Prove2me | Theorems.hex_c1.hex_0a.Thm_GlobalTheory_T_hyperbolic_plane_gram_restriction
-- name    : GlobalTheory.T.hyperbolic_plane_gram_restriction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:14:08.635762+00:00
-- url     : https://prove2.me/theorems/c10aebbf-d330-5c42-b5b2-3f5d08bdf502
-- title:
--   T: hyperbolic plane gram restriction
-- statement:
--   The T construction uses the hyperbolic plane gram restriction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneGramRestrictionStatement.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneGramRestrictionStatement.lean#L12-L29

import Mathlib
import Definitions.hex_e6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneGramRestriction
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_9d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfCartan
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentity
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_2a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneGramRestrictionStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hyperbolic_plane_gram_restriction : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hcm : IsCMExt F E σ) (v : Pl F) (τ : E →ₐ[F] Fv F v)
    (n n₁ : ℕ) (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁), n = n₁ + 2 → form σ W.J H.x H.x = 0 →
    form σ W.J H.y H.y = 0 → form σ W.J H.x H.y = 1 →
    (∀ u, form σ W.J (H.ι *ᵥ u) H.x = 0 ∧ form σ W.J (H.ι *ᵥ u) H.y = 0) → H.ιᵀ * W.J * H.ι.map σ = W₁.J →
    ∀ (εW : F) (hermW : ∀ i j, σ (W.J j i) = algebraMap F E εW * W.J i j) (hJW : IsUnit (W.J.map τ).det)
      (ε₁ : F) (herm₁ : ∀ i j, σ (W₁.J j i) = algebraMap F E ε₁ * W₁.J i j) (hJ₁ : IsUnit (W₁.J.map τ).det)
      (e : (Σ i : Fin 3, Fin (GlobalTheory.IndLineGL.blk3 n₁ i)) ≃ Fin n),
      ∃ c : GL (Fin n) (Fv F v),
        (∀ u ∈ GlobalTheory.SmGL.unipRad (Fv F v) e,
          GlobalTheory.SplitUnitLift.liftU hcm τ W.J εW hermW hJW (c * u * c⁻¹) ∈ unip σ W H) ∧
        (∀ h : GL (Fin n₁) (Fv F v), IsLevi (W₁ := W₁) H 1 (GlobalTheory.SplitUnitLift.liftU hcm τ W₁.J ε₁ herm₁ hJ₁ h)
          (GlobalTheory.SplitUnitLift.liftU hcm τ W.J εW hermW hJW
            (c * GlobalTheory.SmGL.leviEmb (Fv F v) e (GlobalTheory.IndLineGL.midIncl (Fv F v) n₁ h) * c⁻¹))) ∧
        ∀ t₁ t₂ : (Fv F v)ˣ, IsLevi (W₁ := W₁) H (GlobalTheory.JacGeom.idl hcm τ (t₁, t₂⁻¹)) 1
          (GlobalTheory.SplitUnitLift.liftU hcm τ W.J εW hermW hJW
            (c * GlobalTheory.SmGL.leviEmb (Fv F v) e (GlobalTheory.IndLineGL.torusPt (Fv F v) n₁ t₁ t₂) * c⁻¹)) := by sorry
