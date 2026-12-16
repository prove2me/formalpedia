-- Prove2me | Theorems.hex_74.hex_7c.Thm_GlobalTheory_ThK_IndCentre_finite_of_isInd
-- name    : GlobalTheory.ThK.IndCentre.finite_of_isInd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:45:30.471891+00:00
-- url     : https://prove2.me/theorems/747ce14e-fb45-5a86-ba68-2eb1a694bfd8
-- title:
--   Ind Centre: finite of is Ind
-- statement:
--   The Ind Centre construction uses the finite of is Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneLeviActionFormula.lean#L364-L568
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneLeviActionFormula.lean#L364-L568

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_c1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneFormSkew
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_d5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicThird
import Definitions.hex_74.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeBlockConjugate
import Definitions.hex_9d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCharacterCuspIntegral
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
import Definitions.hex_3e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneJacobianIdentityStatement
import Definitions.hex_9e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneLeviActionFormula
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f8.hex_79.Thm_GlobalTheory_LeviHC_MidBlock_blk_castAdd_lt
import Theorems.hex_4e.hex_12.Thm_GlobalTheory_LeviHC_MidBlock_mem_stab
import Theorems.hex_5a.hex_de.Thm_GlobalTheory_LeviHC_MidBlock_qdet_map
import Theorems.hex_de.hex_13.Thm_GlobalTheory_LeviHC_MidBlock_qdet_one
import Theorems.hex_b1.hex_1d.Thm_GlobalTheory_LeviHC_MidBlock_upperSpan_maps
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fc.hex_21.Thm_GlobalTheory_StabLine_mem_stab
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.IndCentre
open GlobalTheory.SmoothForms (gelfA)
open Formalism.REAL (GlRel qdet)
open GlobalTheory.LeviHC.MidBlock (stab mem_stab qdet_map qdet_one upperSpan_maps blk_castAdd_lt)
open GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.CuspTransfer
set_option maxHeartbeats 1000000

theorem GlobalTheory.ThK.IndCentre.finite_of_isInd {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (h : IsCMExt F E σ) (hσ : ∀ x, σ (σ x) = x) {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁}
    (hsk : ∀ i j, σ (Y.J j i) = -Y.J i j) (hn : n = n₁ + 2) (hxx : form σ Y.J H.x H.x = 0) (hyy : form σ Y.J H.y H.y = 0)
    (hxy : form σ Y.J H.x H.y = 1) (horth : ∀ u, form σ Y.J (H.ι *ᵥ u) H.x = 0 ∧ form σ Y.J (H.ι *ᵥ u) H.y = 0)
    (hgram : H.ιᵀ * Y.J * H.ι.map σ = Y₁.J) {c : E} (hc : c ≠ 0) (hJ₁ : IsHermND σ (c • Y₁.J.map σ))
    (hJ : IsHermND σ (c • Y.J.map σ)) {M : UA σ Y₁.J → UA σ Y.J} (hM : ∀ h₁, IsLevi (W₁ := Y₁) H 1 h₁ (M h₁))
    {r : ℕ} {X' Y' : Matrix (Fin n) (Fin (r + 1)) E} (hW : IsWittFrame σ (c • Y.J.map σ) X' Y') (hX' : ∀ k, X' k 0 = H.x k)
    {χ : Chr F E} {Kc : Set (GAd σ (c • Y.J.map σ))} {d : ℕ} {ψs : Fin d → GAd σ (c • Y₁.J.map σ) → ℂ}
    {a : Fin d → GAd σ (c • Y.J.map σ) → ℂ} {Ψ : GAd σ (c • Y.J.map σ) → ℂ} (hΨ : IsInd hσ Y Y₁ H hc X' M χ Kc ψs a Ψ)
    (hψsm : ∀ i, IsSm σ (c • Y₁.J.map σ) (ψs i))
    (hψfin : ∀ i, FiniteDimensional ℂ (Submodule.span ℂ {f | ∃ z, IsCentral σ (c • Y₁.J.map σ) z ∧ f = dop z (ψs i)}))
    (hsm : IsSm σ (c • Y.J.map σ) Ψ) :
    FiniteDimensional ℂ (Submodule.span ℂ {f | ∃ z, IsCentral σ (c • Y.J.map σ) z ∧ f = dop z Ψ}) := by sorry
