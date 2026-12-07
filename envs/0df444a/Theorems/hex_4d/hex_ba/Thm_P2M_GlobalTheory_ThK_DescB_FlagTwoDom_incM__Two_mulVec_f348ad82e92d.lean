-- Prove2me | Theorems.hex_4d.hex_ba.Thm_P2M_GlobalTheory_ThK_DescB_FlagTwoDom_incM__Two_mulVec_f348ad82e92d
-- name    : P2M_GlobalTheory_ThK_DescB_FlagTwoDom_incM__Two_mulVec_f348ad82e92d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:52:33.022514+00:00
-- url     : https://prove2.me/theorems/4dba3d38-2d23-5ff1-bc85-4bfeeaafd4f9
-- title:
--   P2 M Global Theory Th K Desc B Flag Two Dom inc M  Two mul Vec f348ad82e92d: P2 M Global Theory Th K Desc B Flag Two Dom inc M  Two mul Vec f348ad82e92d
-- statement:
--   The P2 M Global Theory Th K Desc B Flag Two Dom inc M  Two mul Vec f348ad82e92d construction uses the P2 M Global Theory Th K Desc B Flag Two Dom inc M  Two mul Vec f348ad82e92d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHaarFundamentalDomainOneFlagTwo.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHaarFundamentalDomainOneFlagTwo.lean#L25-L27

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

theorem P2M_GlobalTheory_ThK_DescB_FlagTwoDom_incM__Two_mulVec_f348ad82e92d (H₁ : Plane E n n₁) (H₂ : Plane E n₁ n₂) (z : Fin n₂ → AE F E) :
    incM F (ιTwo H₁ H₂) *ᵥ z = incM F H₁.ι *ᵥ (incM F H₂.ι *ᵥ z) := by sorry

alias «GlobalTheory».«ThK».«DescB».«FlagTwoDom».«incM_ιTwo_mulVec» := P2M_GlobalTheory_ThK_DescB_FlagTwoDom_incM__Two_mulVec_f348ad82e92d
