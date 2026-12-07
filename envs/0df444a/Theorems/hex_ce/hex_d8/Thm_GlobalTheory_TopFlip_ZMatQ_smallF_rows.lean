-- Prove2me | Theorems.hex_ce.hex_d8.Thm_GlobalTheory_TopFlip_ZMatQ_smallF_rows
-- name    : GlobalTheory.TopFlip.ZMatQ.smallF_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:32:41.792512+00:00
-- url     : https://prove2.me/theorems/ced841c0-43ff-5b02-88cb-2a0982ee1824
-- title:
--   ZMat Q: small F rows
-- statement:
--   The ZMat Q construction uses the small F rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigZetaIntegralEqSmulSmallZetaIntegralOfIntegral.lean#L24-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigZetaIntegralEqSmulSmallZetaIntegralOfIntegral.lean#L24-L45

import Mathlib
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixModelB
import Definitions.hex_d2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAwayUnitOfPowEqOne
import Definitions.hex_60.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZetaIdentityPersistsRowColumnChanges
import Definitions.hex_f0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigZetaIntegralEqSmulSmallZetaIntegralOfIntegral
import Theorems.hex_53.hex_1e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_reindex
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_53.hex_0f.Thm_GlobalTheory_IsLogBounded_reindex
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_55.Thm_GlobalTheory_Orb_IsRegSS_reindex
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory Matrix
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm GlobalTheory.BigNZ GlobalTheory.FlipMatch GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB incM)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW psiLoc chrW)
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopFlip
noncomputable section
open GlobalTheory GlobalTheory.TopFlip GlobalTheory.TopFlip.ZMatQ
open GlobalTheory.FlipMatch.ZMat
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL Formalism.DoubleCosetMeasures.instBorelGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]

theorem GlobalTheory.TopFlip.ZMatQ.smallF_rows {A C C₁ : Type} [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] [Fintype C₁] [DecidableEq C₁] (eC : C ≃ C₁)
    (μ : Measure (GL A k)) [μ.IsHaarMeasure] (ν : kˣ →* ℂˣ)
    {g₀ : GL A k} (hg : g₀ ∈ KO k A) (c : Matrix C C k) (Ψ : Matrix A C₁ k → ℂ) (Y : Matrix A C k) :
      (ν (gdet g₀) : ℂ) * smallF μ ν (fun Y => Ψ (reindex (Equiv.refl _) eC (g₀.val * Y * c))) Y =
        smallF μ ν Ψ (reindex (Equiv.refl _) eC (Y * c)) := by sorry
