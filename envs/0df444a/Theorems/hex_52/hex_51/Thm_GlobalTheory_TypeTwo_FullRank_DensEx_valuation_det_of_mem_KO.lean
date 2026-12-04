-- Prove2me | Theorems.hex_52.hex_51.Thm_GlobalTheory_TypeTwo_FullRank_DensEx_valuation_det_of_mem_KO
-- name    : GlobalTheory.TypeTwo.FullRank.DensEx.valuation_det_of_mem_KO
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:49:07.222405+00:00
-- url     : https://prove2.me/theorems/52515037-a7b5-541d-8f9d-8be312707d19
-- title:
--   Dens Ex: valuation det of mem KO
-- statement:
--   The Dens Ex construction uses the valuation det of mem KO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralMulEqSumCosetInd.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralMulEqSumCosetInd.lean#L36-L43

import Mathlib
import Definitions.hex_76.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseMatApply
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_08.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetEqSumIndicatorOfPeriodic
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_8e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingPiCurry
import Definitions.hex_5a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulEqSumCosetInd
import Theorems.hex_24.hex_7b.Thm_GlobalTheory_StepData_valuation_det_of_mem_KO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.TypeTwo GlobalTheory.TypeTwo.FullRank ValuativeRel Matrix
open scoped Topology
noncomputable section
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasMat
open GlobalTheory GlobalTheory.TypeTwo GlobalTheory.TypeTwo.FullRank GlobalTheory.TypeTwo.FullRank.DensEx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.TypeTwo.FullRank.DensEx.valuation_det_of_mem_KO {m : Type} [Fintype m] [DecidableEq m] {g : GL m k} (hg : g ∈ KO k m) :
    valuation k ((Matrix.GeneralLinearGroup.det g : kˣ) : k) = 1 := by sorry
