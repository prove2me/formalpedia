-- Prove2me | Theorems.hex_66.hex_85.Thm_GlobalTheory_ThK_InducedCons_ParDec_exists_dec
-- name    : GlobalTheory.ThK.InducedCons.ParDec.exists_dec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:40:39.872945+00:00
-- url     : https://prove2.me/theorems/6685677a-7c7f-5736-931f-435f09aa302e
-- title:
--   Par Dec: exists dec
-- statement:
--   The Par Dec construction uses the exists dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneWittIndex.lean#L74-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneWittIndex.lean#L74-L119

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
import Definitions.hex_f8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsParDec
import Definitions.hex_6a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BruhatUnipotentLeviDecomp
import Definitions.hex_b2.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerRestrictsToOrthocomp
import Definitions.hex_4a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneWittIndex
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.InducedCons GlobalTheory.ThK.InducedCons.ParDec
open Matrix GlobalTheory.PlaneProj GlobalTheory.IsoPlaneProj GlobalTheory.IwaIsoPlane
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.InducedCons.ParDec.exists_dec (hcm : IsCMExt F E σ) {n n₁ : ℕ} (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁)
    (hsk : ∀ i j, σ (Y.J j i) = -Y.J i j) (hn : n = n₁ + 2) (hxx : form σ Y.J H.x H.x = 0)
    (hyy : form σ Y.J H.y H.y = 0) (hxy : form σ Y.J H.x H.y = 1)
    (horth : ∀ u, form σ Y.J (H.ι *ᵥ u) H.x = 0 ∧ form σ Y.J (H.ι *ᵥ u) H.y = 0)
    (hgram : H.ιᵀ * Y.J * H.ι.map σ = Y₁.J) (hd : Y₁.J.det ≠ 0) (Msec : UA σ Y₁.J → UA σ Y.J)
    (hMsec : ∀ h₁, IsLevi (W₁ := Y₁) H 1 h₁ (Msec h₁)) (p : UA σ Y.J) (t : (AE F E)ˣ)
    (ht : mat p *ᵥ incV F H.x = t.1 • incV F H.x) :
    ∃ n' ∈ unip σ Y H, ∃ m : UA σ Y.J, IsLevi (W₁ := Y₁) H t 1 m ∧ ∃ h₁ : UA σ Y₁.J, p = n' * m * Msec h₁ := by sorry
