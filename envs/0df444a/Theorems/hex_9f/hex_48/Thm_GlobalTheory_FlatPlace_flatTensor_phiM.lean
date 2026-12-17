-- Prove2me | Theorems.hex_9f.hex_48.Thm_GlobalTheory_FlatPlace_flatTensor_phiM
-- name    : GlobalTheory.FlatPlace.flatTensor_phiM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:03:29.93275+00:00
-- url     : https://prove2.me/theorems/9f485849-fd6b-5d86-80d8-db785c374612
-- title:
--   Flat Place: flat Tensor phi M
-- statement:
--   The Flat Place construction uses the flat Tensor phi M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSignFlatDictionaryAtOnePlaceLargeDepth.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSignFlatDictionaryAtOnePlaceLargeDepth.lean#L86-L90

import Mathlib
import Definitions.hex_a8.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsVEqOne
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_78.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompletionPlaceDataStatement
import Definitions.hex_50.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdEqSumOfFactorwiseLinearExpansionStatement
import Definitions.hex_e0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatTensorPureTensorEqProdLocalFactorsStatement
import Definitions.hex_f4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameLatticePointsEqIntegralMatricesLargeDepthStatement
import Definitions.hex_72.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalCharacterComponentsLargeDepthStatement
import Definitions.hex_cc.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DictionaryPointsLocalMatricesLargeDepthStatement
import Definitions.hex_88.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselFrameOfGridLatticeLargeDepthStatement
import Definitions.hex_14.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiFrameOfGridLatticeLargeDepthStatement
import Definitions.hex_aa.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatDictionaryScalarLargeDepthStatement
import Definitions.hex_e5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArrowLocalModelMovedFramesStatement
import Definitions.hex_01.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeVacuumCombinationLocalModelStatement
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatDictionaryDoubleStepAtPlaceStatement
import Definitions.hex_ff.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatDictionaryLastTwoStepsAtPlaceStatement
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSignFlatDictionaryAtOnePlaceLargeDepth
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_0b.hex_a3.Thm_GlobalTheory_Dict_Patch_moved
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.FlatPlace GlobalTheory.LocMod GlobalTheory.SplitWeil
open GlobalTheory.SplitFlip (Grid Edge oppositePath)
open GlobalTheory GlobalTheory.FlatPlace
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (Γ : Grid k)

theorem GlobalTheory.FlatPlace.flatTensor_phiM [MeasurableSpace k] [BorelSpace k] (hs : 1 ≤ Γ.s) (ψ : AddChar k Circle) (ν : Measure k) (keep : Bool)
    (ε g : Γ.VertexGroup) (φ : ∀ b : Edge, Matrix (Fin (Γ.rank b.tgt)) (Fin (Γ.rank b.src)) k → ℂ) (x : ColArgs Γ) (y : RowArgs Γ) :
    flatTensor hs ψ ν (Γ.lines₂ (oppositePath Γ.m) (phiM Γ (ε * g) g φ)) x y =
      zetaLoc Γ keep ε g * flatTensor hs ψ ν (moved Γ keep g (Γ.lines₂ (oppositePath Γ.m) φ)) x y := by sorry
