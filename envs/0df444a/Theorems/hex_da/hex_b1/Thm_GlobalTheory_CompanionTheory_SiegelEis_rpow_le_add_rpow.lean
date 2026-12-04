-- Prove2me | Theorems.hex_da.hex_b1.Thm_GlobalTheory_CompanionTheory_SiegelEis_rpow_le_add_rpow
-- name    : GlobalTheory.CompanionTheory.SiegelEis.rpow_le_add_rpow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:42:22.020056+00:00
-- url     : https://prove2.me/theorems/dab1e94e-f3d3-5ca8-a5e2-ccc766e80cf6
-- title:
--   Siegel Eis: rpow le add rpow
-- statement:
--   The Siegel Eis construction uses the rpow le add rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinSeriesContinuation.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinSeriesContinuation.lean#L16-L24

import Mathlib
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_85.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactStandardMaximalStatement
import Definitions.hex_18.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightContinuousPosStatement
import Definitions.hex_a9.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatSectionGrowthBoundStatement
import Definitions.hex_d9.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSeriesConvergentStatement
import Definitions.hex_71.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSeriesContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelEis

theorem GlobalTheory.CompanionTheory.SiegelEis.rpow_le_add_rpow {A u c d : ℝ} (hA : 0 < A) (hc : c ≤ u) (hd : u ≤ d) :
    A ^ u ≤ A ^ c + A ^ d := by sorry
