-- Prove2me | Theorems.hex_c7.hex_03.Thm_P2M_PositivityTheory_SiegelWeilFormula_KSing_toGR__of_11c45487743a
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KSing_toGR__of_11c45487743a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:33:48.57162+00:00
-- url     : https://prove2.me/theorems/c7032434-b9e7-5348-b635-c84db7846ffa
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KSing to GR  of 11c45487743a: P2 M Positivity Theory Siegel Weil Formula KSing to GR  of 11c45487743a
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KSing to GR  of 11c45487743a construction uses the P2 M Positivity Theory Siegel Weil Formula KSing to GR  of 11c45487743a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SingularHermitian/ContinuousMkG.lean#L39-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SingularHermitian/ContinuousMkG.lean#L39-L39

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_60.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TsContinuousNU
import Definitions.hex_d3.hex_ec.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SingularHermitian_ContinuousMkG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KSing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KSing_toGR__of_11c45487743a {M : M2 n} (hM : InG M) : toGR' M = mkG M hM := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KSing».«toGR'_of» := P2M_PositivityTheory_SiegelWeilFormula_KSing_toGR__of_11c45487743a
