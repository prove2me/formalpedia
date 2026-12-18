-- Prove2me | Theorems.hex_9d.hex_17.Thm_PositivityTheory_SiegelWeilFormula_Ald_model_existence_of_siegel_small
-- name    : PositivityTheory.SiegelWeilFormula.Ald.model_existence_of_siegel_small
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:56:42.579065+00:00
-- url     : https://prove2.me/theorems/9d173eba-02d5-5627-8876-a1f1c2963580
-- title:
--   Ald: model existence of siegel small
-- statement:
--   The Ald construction uses the model existence of siegel small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ModelExistenceOfSiegelSmall.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ModelExistenceOfSiegelSmall.lean#L14-L15

import Definitions.hex_a8.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ModelW
import Definitions.hex_b7.hex_0d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_PartCharInvAlt
import Definitions.hex_fc.hex_60.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_EmbQMapApply
import Definitions.hex_69.hex_af.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_BilinearFormExamples_EDApply
import Definitions.hex_0e.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ModelExistenceOfSiegelSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald

theorem PositivityTheory.SiegelWeilFormula.Ald.model_existence_of_siegel_small (hG : SiegelSmall) (hS : SmallS) : ModelEx := by sorry
