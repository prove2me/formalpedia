-- Prove2me | Theorems.hex_50.hex_6d.Thm_GlobalTheory_KeptRows_transfer_good
-- name    : GlobalTheory.KeptRows.transfer_good
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:56:44.221308+00:00
-- url     : https://prove2.me/theorems/506d5f8e-bc46-5dc7-ab14-9a6c4306c611
-- title:
--   Kept Rows: transfer good
-- statement:
--   The Kept Rows construction uses the transfer good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftAdjointKeepsSphericalPartsOffTuple.lean#L48-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftAdjointKeepsSphericalPartsOffTuple.lean#L48-L122

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_80.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSphericalOperatorsRowsNormalEigenspaces
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperators
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwoSidedHeckePartnerInertPrime
import Definitions.hex_22.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitPrimeHeckeTransferCompositeLift
import Definitions.hex_06.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdjoinSplitHeckeGeneratorsDualsSpherical
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_3b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightCocharacterEqOfGoodPlaces
import Definitions.hex_ff.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurConstantsExistOnChainOfCuspRapidDecay
import Definitions.hex_cd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftIntegOfCuspRapidDecay
import Definitions.hex_29.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpsTuple
import Definitions.hex_3a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftAdjointPreservesHeckeEigenvectorsMatcheStatement
import Definitions.hex_88.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SingleSplitLabMemSpan
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EigSpan
import Definitions.hex_11.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOfSplitVec
import Definitions.hex_95.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftAdjointKeepsSphericalPartsOffTuple
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_SmVec_GelfScalar_LinAdjOn_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.KeptRows
open GlobalTheory.Hk3
open Polynomial GlobalTheory.Hk3.SplitChain
open Formalism.L2.Col (heckePolyOf blockPoly)
set_option maxHeartbeats 1000000

theorem GlobalTheory.KeptRows.transfer_good {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type}
    {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
    (F : Face D A) (hL : GlobalTheory.Chain.LiftInteg D) (hC : Core R F) (hS : SchurAll R) (t : T) (P : Pl D.host.E) (hG : Good R t P)
    (hP : Formalism.DivisionValues.conjPl P ≠ P) :
    ∃ (z : ℕ → ℕ → ℂ) (c : ℂ) (B : ℂ[X]), c ≠ 0 ∧ B ≠ 0 ∧
      (∀ k, k ≤ D.sp.X'.rank → MatchE R t P (Finsupp.single (splitLab D.sp.X'.rank k) 1) (splitC (Yc D 0).rank (z k))) ∧
      ∀ a : ℕ → ℂ, heckePolyOf D.sp.X'.rank (Ideal.absNorm P.asIdeal)
          (fun k => ∑ j ∈ Finset.range ((Yc D 0).rank + 1), z k j * a j) =
        (heckePolyOf (Yc D 0).rank (Ideal.absNorm P.asIdeal) a).comp (C c * X) * B := by sorry
