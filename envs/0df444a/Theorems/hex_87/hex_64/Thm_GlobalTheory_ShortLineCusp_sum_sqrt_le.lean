-- Prove2me | Theorems.hex_87.hex_64.Thm_GlobalTheory_ShortLineCusp_sum_sqrt_le
-- name    : GlobalTheory.ShortLineCusp.sum_sqrt_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T22:02:31.501489+00:00
-- url     : https://prove2.me/theorems/87642aa0-be20-5b7c-b6ab-0d4a190ad5a7
-- title:
--   Short Line Cusp: sum sqrt le
-- statement:
--   The Short Line Cusp construction uses the sum sqrt le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormCuspFormLeOfShortLine.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormCuspFormLeOfShortLine.lean#L25-L32

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_6d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormLeOfCuspidalVariationUnipotentRadical
import Definitions.hex_5b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryGroupTwoModelsRationalRealUnipotentDictio
import Definitions.hex_ce.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicPointExistsIsotropicReductionOfSmallSStatement
import Definitions.hex_ff.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeastSizePowMulSqrtAbsNormLeProdNormsStatement
import Definitions.hex_36.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInstanceFramesOfDiagonalFrameSelfDualStatement
import Definitions.hex_ae.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicPointRationalLatticeUnitaryModelIsoEqStatement
import Definitions.hex_b1.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalVectorNormAdelicPointTwoModelsEqStatement
import Definitions.hex_fa.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrincipalCongruenceMemLatticeCongruenceLevelStatement
import Definitions.hex_ea.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LipschitzBoundRealUnipotentActionStatement
import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_64.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormCuspFormLeOfShortLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ShortLineCusp

theorem GlobalTheory.ShortLineCusp.sum_sqrt_le (ι : Type) [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i, Real.sqrt (a i) ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, a i) := by sorry
