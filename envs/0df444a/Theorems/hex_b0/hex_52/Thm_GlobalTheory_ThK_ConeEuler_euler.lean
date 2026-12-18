-- Prove2me | Theorems.hex_b0.hex_52.Thm_GlobalTheory_ThK_ConeEuler_euler
-- name    : GlobalTheory.ThK.ConeEuler.euler
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:34:31.358587+00:00
-- url     : https://prove2.me/theorems/b052a8cd-c829-543a-ab73-766c3a4ab886
-- title:
--   Cone Euler: euler
-- statement:
--   The Cone Euler construction uses the euler property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Euler.lean#L25-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Euler.lean#L25-L117

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_b0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalFactorDecompositionStatement
import Definitions.hex_d1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerNormalizedLocalProductStatement
import Definitions.hex_44.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationLocalStatement
import Definitions.hex_93.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationKernelStatement
import Definitions.hex_54.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationExtStatement
import Definitions.hex_38.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEvaluationIsoCaseAStatement
import Definitions.hex_4a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Euler
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_86.hex_9f.Thm_GlobalTheory_Doubling_IsKFinite_prod
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.ConeEuler.euler (hPr : GlobalTheory.FunPr.Hypotheses₂) (B : Base F E) {b a' : ℕ} (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b)
    (H' : Plane E (b + 2 + a') (b + a')) (hC : CfgA B G G₁ H H')
    (e : Fn F (b + 2) (b + 2 + a') →ₗ[ℂ] Fn F b (b + a')) (he : IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e)
    (ei : SInf F (Fin (b + 2) × Fin (b + 2 + a')) →L[ℂ] SInf F (Fin b × Fin (b + a')))
    (ev : ∀ v : Pl F, ((Fin (b + 2) × Fin (b + 2 + a') → Fv F v) → ℂ) →ₗ[ℂ] (Fin b × Fin (b + a') → Fv F v) → ℂ)
    (hloc : ei ≠ 0 ∧ (∀ v, ev v (G.M.vac v) = G₁.M.vac v ∧ (SB _).map (ev v) = SB _) ∧
      ∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = G.M.vac v) → e (pure f φ) = pure (ei f) fun v => ev v (φ v))
    (K : Subgroup (UA σ G.V.J)) (hK : IsStab B K)
    (μK : Measure K) (μ : Measure (AE F E)ˣ) [hμK : μK.IsHaarMeasure] [hμ : μ.IsHaarMeasure]
    (μKv : ∀ v : Pl F, Measure (KAt K (evFin F v))) (hμKv : ∀ v, IsNormK K (evFin F v) (μKv v))
    (μEv : ∀ v : Pl F, Measure (idelesAt E (evFin F v))) (hμEv : ∀ v, IsNormE E v (μEv v))
    (μKi : Measure (KAt K (evI F))) (hμKi : IsNormK K (evI F) μKi) (μEi : Measure (idelesAt E (evI F)))
    [hμEi : μEi.IsHaarMeasure] :
    ∃ κ₀ : ℂ, κ₀ ≠ 0 ∧ ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
      G₁.M.IsGood B.ψ →
      (∀ (f : SInf F (Fin (b + 2) × Fin (b + 2 + a'))) (φ : ∀ v : Pl F, (Fin (b + 2) × Fin (b + 2 + a') → Fv F v) → ℂ)
        (T : Finset (Pl F)), (∀ v, φ v ∈ SB _) → (∀ v ∉ T, φ v = G.M.vac v) → ∀ y : Fin b × Fin (b + a') → AF F,
        Integrable (fun p : K × (AE F E)ˣ => e (G.M.co.rho B.ψ (shiftA H H' p.2) (om (p.1.1, 1) (pure f φ))) y *
          (X.ν p.2 : ℂ) * ((absE F E p.2 : ℝ) : ℂ) ^ ((b + 2 - a') / 2)) (μK.prod μ) ∧
        Multipliable (fun v => coneFin B G.M om v (ev v) K (μKv v) (μEv v) (shiftA H H') X.ν ((b + 2 - a') / 2) (φ v)
          fun i => evFin F v (y i)) ∧
        cone B G.M om e K μK μ (shiftA H H') X.ν ((b + 2 - a') / 2) (pure f φ) y =
          κ₀ * coneInfFun B G.M om ei K μKi μEi (shiftA H H') X.ν ((b + 2 - a') / 2) f (fun i => evI F (y i)) *
            ∏' v, coneFin B G.M om v (ev v) K (μKv v) (μEv v) (shiftA H H') X.ν ((b + 2 - a') / 2) (φ v) fun i => evFin F v (y i)) ∧
      ∀ f : SInf F (Fin (b + 2) × Fin (b + 2 + a')), ∃ g : SInf F (Fin b × Fin (b + a')),
        ⇑g = coneInfFun B G.M om ei K μKi μEi (shiftA H H') X.ν ((b + 2 - a') / 2) f ∧
        (f ∈ G.M.Pol B.ψ B.emb → g ∈ G₁.M.Pol B.ψ B.emb) := by sorry
