-- Prove2me | Theorems.hex_61.hex_99.Thm_GlobalTheory_SeeSaw_LevelData_mul_sec
-- name    : GlobalTheory.SeeSaw.LevelData.mul_sec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T22:37:42.019116+00:00
-- url     : https://prove2.me/theorems/61991da8-6c14-5270-aa0d-950b198a635a
-- title:
--   Level Data: mul sec
-- statement:
--   The Level Data construction uses the mul sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntIffFrame.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntIffFrame.lean#L87-L92

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_4e.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsComOfOf
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHeisenbergCombinationSplitPlaceDatum
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_4c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompIncAAlgebraMap
import Definitions.hex_0a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAtTypeAndOrd
import Definitions.hex_8a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceCharacterConductorIntegers
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointComponentMemSpanOfLatticeGenerators
import Definitions.hex_58.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormalFramesAndBasePointSplitPlace
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_11.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IncAMulMemIntAt
import Definitions.hex_b0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NatCastNotMemUnderSq
import Definitions.hex_12.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointHeckeComponentTameAndResidualStatement
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntIffFrame
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms
open NumberField IsDedekindDomain Matrix MeasureTheory ValuativeRel GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.AdForm GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.LevelData
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge GlobalTheory.LocMod
open Formalism.L2.Col (IntAt redP qOf)
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SeeSaw.LevelData.mul_sec (q : GlobalTheory.FinPl.SplitPt D k) (x : AE D) (y : k) : x * q.sec y = q.sec (q.pr x * y) := by sorry
