-- Prove2me | Theorems.hex_bd.hex_2a.Thm_SiegelEisensteinSeries_Grp_mem_parS_siegelS
-- name    : SiegelEisensteinSeries.Grp.mem_parS_siegelS
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:44:26.989956+00:00
-- url     : https://prove2.me/theorems/bd2ac519-20d0-524c-80f9-36878cc01ccf
-- title:
--   Grp: mem par S siegel S
-- statement:
--   The Grp construction uses the mem par S siegel S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/BlockTriangularFrames/SiegelParabolicEqStabiliserCols.lean#L177-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/BlockTriangularFrames/SiegelParabolicEqStabiliserCols.lean#L177-L185

import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_52.hex_0b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_BlockTriangularFrames_SiegelParabolicEqStabiliserCols
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open SiegelEisensteinSeries SiegelEisensteinSeries.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}

theorem SiegelEisensteinSeries.Grp.mem_parS_siegelS {b : GL (Fin n ⊕ Fin n) E} (hn : 0 < n) {g : G2 σ Y} :
    g ∈ parS σ Y b (siegelS hn) ↔ ∀ i j, inFrame b g (Sum.inr i) (Sum.inl j) = 0 := by sorry
