-- Prove2me | Theorems.hex_cd.hex_df.Thm_PositivityTheory_SiegelWeilFormula_Ald_ldEx_of_leaves
-- name    : PositivityTheory.SiegelWeilFormula.Ald.ldEx_of_leaves
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:01:12.38949+00:00
-- url     : https://prove2.me/theorems/cddfeb60-f5ea-54b9-b216-59e0a5706e95
-- title:
--   Ald: ld Ex of leaves
-- statement:
--   The Ald construction uses the ld Ex of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/LdExOfLeaves.lean#L32-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/LdExOfLeaves.lean#L32-L49

import Definitions.hex_73.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_Em0Injective
import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_LdExOfLeaves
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

theorem PositivityTheory.SiegelWeilFormula.Ald.ldEx_of_leaves (h1 : YFrame) (h2 : JEx) (h3 : KStd) (h4 : HgtPull) (h5 : ModelEx) : TAll → AuxiliaryPrimeFunction → LDEx := by sorry
