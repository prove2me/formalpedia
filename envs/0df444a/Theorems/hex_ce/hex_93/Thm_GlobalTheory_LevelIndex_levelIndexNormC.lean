-- Prove2me | Theorems.hex_ce.hex_93.Thm_GlobalTheory_LevelIndex_levelIndexNormC
-- name    : GlobalTheory.LevelIndex.levelIndexNormC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:43:37.320845+00:00
-- url     : https://prove2.me/theorems/ce93e05b-aa35-5846-81f7-82fd2e5a2255
-- title:
--   Level Index: level Index Norm C
-- statement:
--   The Level Index construction uses the level Index Norm C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLevelIndexMulSchwartzNormFormula.lean#L24-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLevelIndexMulSchwartzNormFormula.lean#L24-L68

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_c1.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LocalIntegralGL
import Definitions.hex_d2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelLeStabilizerSelfDualLatticeFrameStatement
import Definitions.hex_65.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardGLDivParabolicIndexFiniteFieldStatement
import Definitions.hex_8e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelAndTwistPlacesSplitDistinctStatement
import Definitions.hex_12.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexLevelSelfDualStabilizerEqProdLocalStatement
import Definitions.hex_f7.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelVectorSquareNormEqProdLocalVolumesStatement
import Definitions.hex_5f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLevelIndexMulSchwartzNormFormula
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.LiftRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
open Formalism.L2.DIV (kP Pl LevelP)
open GlobalTheory GlobalTheory.LevelIndex

theorem GlobalTheory.LevelIndex.levelIndexNormC : GlobalTheory.IndefiniteRowSideFullHecke.LocalIntegralGL.LocalIntegralSingleBlock → ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.PlaceModels D → LevelIndexNormC R F := by sorry
