-- Prove2me | Theorems.hex_8f.hex_54.Thm_GlobalTheory_ThKLevel_average_core
-- name    : GlobalTheory.ThKLevel.average_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T05:00:13.455472+00:00
-- url     : https://prove2.me/theorems/8f54b60e-8cba-50c3-9fd5-cddeda6e94b3
-- title:
--   Th KLevel: average core
-- statement:
--   The Th KLevel construction uses the average core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedThetaDescentNonvanishing.lean#L80-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedThetaDescentNonvanishing.lean#L80-L201

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaExistsDataStatement
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLocalGlobalStatement
import Definitions.hex_0f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaFinitePlacesStatement
import Definitions.hex_23.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMatchedVanishingStatement
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_3c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLocalSymmetryStatement
import Definitions.hex_e7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAveragingProjectionStatement
import Definitions.hex_6a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaDescentNonvanishing
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.ThKLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThKLevel.average_core {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} (B : Base F E) (M : Model σ Y W) (om' : Rep σ Y W)
    (D : Submodule ℂ (Fn F n d)) (μ : Measure (UA σ W.J)) (𝓕 : Set (UA σ W.J))
    (hstF : ∀ v : Pl F, ∀ h ∈ UAt σ W (evFin F v), ∀ Φ ∈ D, om' (1, h) Φ ∈ D)
    (hstK : ∀ k ∈ KInf σ W B.emb, ∀ Φ ∈ D, om' (1, k) Φ ∈ D)
    (hlin : ∀ Φ ∈ D, ∀ Ψ ∈ D, ∀ c : ℂ, M.I om' (Φ + c • Ψ) = M.I om' Φ + c • M.I om' Ψ)
    (hrinv : ∀ Φ ∈ D, ∀ Ψ ∈ D, ∀ h : UA σ W.J, ∫ x in 𝓕, M.I om' Φ (x * h) * starRingEnd ℂ (M.I om' Ψ (x * h)) ∂μ =
      ∫ x in 𝓕, M.I om' Φ x * starRingEnd ℂ (M.I om' Ψ x) ∂μ)
    (hsq : ∀ Φ ∈ D, ∀ h : UA σ W.J, MemLp (fun x => M.I om' Φ (x * h)) 2 (μ.restrict 𝓕))
    (Φ : D) (L : Subgroup (UA σ W.J)) (hLfin : (L : Set (UA σ W.J)) ⊆ GlobalTheory.ThKAdm.FinPt σ W)
    (hLΦ : ∀ l ∈ L, om' (1, l) (Φ : Fn F n d) = Φ)
    (hrep : ∀ Ψ ∈ D, ∃ s : Finset (UA σ W.J), (∀ g ∈ s, g ∈ Subgroup.closure (⋃ v : Pl F, UAt σ W (evFin F v))) ∧
      ∀ l ∈ L, ∃ g ∈ s, om' (1, l) Ψ = om' (1, g) Ψ) :
    ∃ P : D →ₗ[ℂ] D, P Φ = Φ ∧ (∀ Ψ, P (P Ψ) = P Ψ) ∧
      (∀ Ψ Ψ' : D, ∫ x in 𝓕, M.I om' ((P Ψ : D) : Fn F n d) x * starRingEnd ℂ (M.I om' ((Ψ' : D) : Fn F n d) x) ∂μ =
        ∫ x in 𝓕, M.I om' ((Ψ : D) : Fn F n d) x * starRingEnd ℂ (M.I om' ((P Ψ' : D) : Fn F n d) x) ∂μ) ∧
      (∀ N : Submodule ℂ (Fn F n d), GlobalTheory.ThetaFac.WStable B om' D N → N ≤ D → ∀ Ψ : D,
        ((Ψ : D) : Fn F n d) ∈ N → ((P Ψ : D) : Fn F n d) ∈ N) ∧
      (∀ Ψ : D, ∀ l ∈ L, om' (1, l) ((P Ψ : D) : Fn F n d) = ((P Ψ : D) : Fn F n d)) ∧
      (∀ k ∈ KInf σ W B.emb, ∀ Ψ Ψ' : D, ((Ψ' : D) : Fn F n d) = om' (1, k) ((Ψ : D) : Fn F n d) →
        ((P Ψ' : D) : Fn F n d) = om' (1, k) ((P Ψ : D) : Fn F n d)) := by sorry
