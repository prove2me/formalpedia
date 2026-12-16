-- Prove2me | Theorems.hex_c2.hex_24.Thm_GlobalTheory_GoodMetric_FrameChange_poinWt_mem
-- name    : GlobalTheory.GoodMetric.FrameChange.poinWt_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:57:50.31948+00:00
-- url     : https://prove2.me/theorems/c2245498-0a58-501b-8a8a-ff621fcfdb92
-- title:
--   Frame Change: poin Wt mem
-- statement:
--   The Frame Change construction uses the poin Wt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MumfordGoodGrowthBoundHolomorphicFrameChange.lean#L153-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MumfordGoodGrowthBoundHolomorphicFrameChange.lean#L153-L164

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_a4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormLeOpNormBlockDiagonal
import Definitions.hex_96.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordGoodGrowthBoundHolomorphicFrameChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open Matrix
open scoped ComplexOrder Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.FrameChange
variable {K : Type} [Fintype K]
variable {M N : Matrix K K ℂ} {x y : ℝ}

theorem GlobalTheory.GoodMetric.FrameChange.poinWt_mem {n : ℕ} (S : Finset (Fin n)) {v : ReciprocityTheory.L2DbarEstimates.V n} (hv : ‖v‖ < 1) (a : Fin n) :
    0 ≤ poinWt S v a ∧ poinWt S v a ≤ 1 := by sorry
