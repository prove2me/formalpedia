-- Prove2me | Theorems.hex_7e.hex_e8.Thm_GlobalTheory_SqTower_gbig_and
-- name    : GlobalTheory.SqTower.gbig_and
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T04:39:23.905227+00:00
-- url     : https://prove2.me/theorems/7ee853ef-a17f-5d63-adbc-de22df4108f7
-- title:
--   Sq Tower: gbig and
-- statement:
--   The Sq Tower construction uses the gbig and property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TowerOfThetaMatching.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TowerOfThetaMatching.lean#L28-L36

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStageConstantTriangleStatement
import Definitions.hex_b1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorOfStageTriangleStatement
import Definitions.hex_45.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageTriangleFactorStepSecondStatement
import Definitions.hex_2e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageTriangleFactorStepFirstStatement
import Definitions.hex_77.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomConstantOfBaseStageStatement
import Definitions.hex_7a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerOfThetaMatching
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SqTower

theorem GlobalTheory.SqTower.gbig_and {Q₁ Q₂ : GP} (h₁ : GBig Q₁) (h₂ : GBig Q₂) : GBig (fun G μ C x b => Q₁ G μ C x b ∧ Q₂ G μ C x b) := by sorry
