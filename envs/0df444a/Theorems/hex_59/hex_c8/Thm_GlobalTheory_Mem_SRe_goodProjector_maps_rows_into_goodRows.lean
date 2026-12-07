-- Prove2me | Theorems.hex_59.hex_c8.Thm_GlobalTheory_Mem_SRe_goodProjector_maps_rows_into_goodRows
-- name    : GlobalTheory.Mem.SRe.goodProjector_maps_rows_into_goodRows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:08:01.129306+00:00
-- url     : https://prove2.me/theorems/59c8608a-7f75-579f-9901-a9ac31114f3f
-- title:
--   SRe: good Projector maps rows into good Rows
-- statement:
--   The SRe construction uses the good Projector maps rows into good Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EvaluationGoodRowsToConjugateGoodRows.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EvaluationGoodRowsToConjugateGoodRows.lean#L38-L54

import Mathlib
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_87.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalActIntertwines
import Definitions.hex_50.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorLevelMultiplicitySpaceMemGoodRows
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionEqZeroOfNoLift
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_e0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EgEqStep
import Definitions.hex_53.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvaluationGoodRowsToConjugateGoodRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe
variable {D : D7} {G' : Type} [Group G'] [Fintype G'] {Pl0 T : Type} {A : FamIn D.what₂.LL G' Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.Mem.SRe.goodProjector_maps_rows_into_goodRows {R : RealDat D A Ks} {F : Face D A} (hl : R.toLevCh.Is A.μ0) (hi : R.models_inf)
    {σ : G0g D.nd ≃* G'} (hC : LevelMatchC R σ) {S : MMap (MP R)} (hS : S ∈ MultR R F) :
    postOn (MP R) R.e0 S ∈ EP R F := by sorry
