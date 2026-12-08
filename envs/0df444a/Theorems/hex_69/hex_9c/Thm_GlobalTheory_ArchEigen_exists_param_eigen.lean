-- Prove2me | Theorems.hex_69.hex_9c.Thm_GlobalTheory_ArchEigen_exists_param_eigen
-- name    : GlobalTheory.ArchEigen.exists_param_eigen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:26:45.387382+00:00
-- url     : https://prove2.me/theorems/699cfacc-cfbe-5b45-8f13-1e9a2e6587af
-- title:
--   Arch Eigen: exists param eigen
-- statement:
--   The Arch Eigen construction uses the exists param eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeATripleFourth.lean#L51-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeATripleFourth.lean#L51-L174

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_58.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsInf
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeminormWeylAlg
import Definitions.hex_04.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartFoldStatement
import Definitions.hex_15.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairPeriodIdentityCaseA
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRApply
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATwoTriplesIdentityFirstStatement
import Definitions.hex_02.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATwoTriplesIdentitySecondStatement
import Definitions.hex_ea.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeATripleFourth
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Classical
open GlobalTheory GlobalTheory.ArchEigen

theorem GlobalTheory.ArchEigen.exists_param_eigen : ∀ (hKP : GlobalTheory.ThK.KP) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a'))
    (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W)
    (hCfg : CfgA B G G₁ H H') (hT : IsTriple B G X om om') (hT₁ : IsTriple B G₁ X om₁ om₁')
    (e : Fn F (b + 2) (b + 2 + a') →ₗ[ℂ] Fn F b (b + a')) (he : IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e)
    (ei : SInf F (Fin (b + 2) × Fin (b + 2 + a')) →L[ℂ] SInf F (Fin b × Fin (b + a')))
    (ev : ∀ v : Pl F, ((Fin (b + 2) × Fin (b + 2 + a') → Fv F v) → ℂ) →ₗ[ℂ] (Fin b × Fin (b + a') → Fv F v) → ℂ)
    (hei : ei ≠ 0) (hev : ∀ v, ev v (G.M.vac v) = G₁.M.vac v ∧ (SB _).map (ev v) = SB _)
    (hpure : ∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = G.M.vac v) → e (pure f φ) = pure (ei f) fun v => ev v (φ v))
    (K : Subgroup (UA σ G.V.J)) (hK : IsStab B K) (f₀ : SInf F (Fin (b + 2) × Fin (b + 2 + a'))),
    ∃ (m : ℕ) (Λ₁ Λ₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin (b + 2) × Fin (b + 2 + a') → mixedEmbedding.mixedSpace F))
      (π : KAt K (evI F) × idelesAt E (evI F) → EuclideanSpace ℝ (Fin m)) (W' : Set (EuclideanSpace ℝ (Fin m))),
      Continuous π ∧ IsOpen W' ∧ π (1, 1) ∈ W' ∧ (∀ S, IsCompact S → S ⊆ W' → IsCompact (π ⁻¹' S)) ∧
      (∀ p, π p = π (1, 1) → mat p.1.1⁻¹ *ᵥ ((p.2.1 : AE F E) • incV F H.x) = incV F H.x) ∧
      ∀ (p : KAt K (evI F) × idelesAt E (evI F)) (y : Fin b × Fin (b + a') → mixedEmbedding.mixedSpace F),
        ∃ ℓ : SInf F (Fin (b + 2) × Fin (b + 2 + a')) →L[ℂ] ℂ,
          (∀ g, ℓ g = ei (locOpInf (G.M.co.rho B.ψ (partInf F (shiftA H H' p.2.1))) (locOpInf (om (p.1.1, 1)) g)) y) ∧
          ∀ (s : EuclideanSpace ℝ (Fin m)) (g : SInf F (Fin (b + 2) × Fin (b + 2 + a'))),
            ⇑g = GlobalTheory.ArchUniq.schrF (GlobalTheory.ArchUniq.trP F (Fin (b + 2) × Fin (b + 2 + a'))) (Λ₁ s, Λ₂ s) ⇑f₀ →
            ℓ g = Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ s (π p) : ℝ) : ℂ)) * ℓ f₀ := by sorry
