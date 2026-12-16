-- Prove2me | Theorems.hex_5e.hex_ba.Thm_GlobalTheory_LevFrame_gl_smul_pi_one
-- name    : GlobalTheory.LevFrame.gl_smul_pi_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:38:26.013343+00:00
-- url     : https://prove2.me/theorems/5eba9ae5-0744-54c7-9a96-ab99b63322cb
-- title:
--   Lev Frame: gl smul pi one
-- statement:
--   The Lev Frame construction uses the gl smul pi one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FramedCongruenceElementMemPrincipalCongruence.lean#L27-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FramedCongruenceElementMemPrincipalCongruence.lean#L27-L45

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFrameProperties
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_17.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLatticeCompletionAtPlacesOfFinPartMemHatLatti
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_f5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceIdempotentActsOnSupportedAndOffStatement
import Definitions.hex_12.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubMemLatticeCompletionOfSupportedPlacesStatement
import Definitions.hex_25.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameCongruentSubOneMulVecMemIdealLatticeCompletStatement
import Definitions.hex_2c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjPlaceIdealMulLatticeCompletionEqStatement
import Definitions.hex_66.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegerOutsidePrimePowDvdMaximalIdealPowStatement
import Definitions.hex_89.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridModulusExactOrderWitnessStatement
import Definitions.hex_b5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FramedCongruenceElementMemPrincipalCongruence
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open ValuativeRel
open scoped Pointwise
open GlobalTheory GlobalTheory.LevFrame

theorem GlobalTheory.LevFrame.gl_smul_pi_one {k : Type} [Field k] [ValuativeRel k] {n : Type} [Fintype n] [DecidableEq n] (k₀ : GL n 𝒪[k]) :
    Matrix.GeneralLinearGroup.map (algebraMap 𝒪[k] k) k₀ • (Submodule.pi Set.univ fun _ : n => (1 : Submodule 𝒪[k] k)) =
      Submodule.pi Set.univ fun _ : n => (1 : Submodule 𝒪[k] k) := by sorry
