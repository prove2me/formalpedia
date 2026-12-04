-- Prove2me | Theorems.hex_b1.hex_36.Thm_SiegelEisensteinSeries_Grp_block_inclusion_left_cancel
-- name    : SiegelEisensteinSeries.Grp.block_inclusion_left_cancel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:18:35.077488+00:00
-- url     : https://prove2.me/theorems/b1365f96-1072-58db-b668-583f2c7f5e72
-- title:
--   Grp: block inclusion left cancel
-- statement:
--   The Grp construction uses the block inclusion left cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/BlockTriangularFrames/SiegelParabolicEqStabiliserCols.lean#L154-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/BlockTriangularFrames/SiegelParabolicEqStabiliserCols.lean#L154-L157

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
variable {R : Type*} [CommRing R]

theorem SiegelEisensteinSeries.Grp.block_inclusion_left_cancel {C C' : Matrix (Fin n) (Fin n) R} (h : iota1 R n * C = iota1 R n * C') : C = C' := by sorry
