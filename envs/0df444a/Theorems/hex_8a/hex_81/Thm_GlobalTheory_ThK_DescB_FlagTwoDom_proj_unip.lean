-- Prove2me | Theorems.hex_8a.hex_81.Thm_GlobalTheory_ThK_DescB_FlagTwoDom_proj_unip
-- name    : GlobalTheory.ThK.DescB.FlagTwoDom.proj_unip
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:54:26.580046+00:00
-- url     : https://prove2.me/theorems/8a81c4f5-9909-586d-8ca6-929eac4250ea
-- title:
--   Flag Two Dom: proj unip
-- statement:
--   The Flag Two Dom construction uses the proj unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHaarFundamentalDomainOneFlagTwo.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHaarFundamentalDomainOneFlagTwo.lean#L43-L51

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_00.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCentreLawZero
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantSemi
import Definitions.hex_b8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainEmbSuccMulVec
import Definitions.hex_c8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneIntegralSkewHermitianTwist
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementDet
import Definitions.hex_b7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviIsoPlaneUnique
import Definitions.hex_84.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteTopologyRationalUnitary
import Definitions.hex_89.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleIsotropicTowerStepTwo
import Definitions.hex_73.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarFundamentalDomainOneFlagTwo
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.PlaneTwo
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.FlagTwoDom
open Matrix GlobalTheory.ThK.FlagSemi GlobalTheory.LeviUnitary
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n n₁ n₂ : ℕ}

theorem GlobalTheory.ThK.DescB.FlagTwoDom.proj_unip {Y : Spc F E n} {J₁ : Matrix (Fin n₁) (Fin n₁) E} {H : Plane E n n₁}
    {π : Matrix (Fin n₁) (Fin n) E} (hF : IsFrame σ Y.J J₁ H π) {m : UA σ Y.J} (hm : m ∈ unip σ Y H)
    (y : Fin n₁ → AE F E) (c : AE F E) :
    incM F π *ᵥ (mat m *ᵥ (incM F H.ι *ᵥ y + c • incV F H.x)) = y := by sorry
