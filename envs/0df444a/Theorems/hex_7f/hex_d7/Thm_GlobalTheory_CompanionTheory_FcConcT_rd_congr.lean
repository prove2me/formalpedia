-- Prove2me | Theorems.hex_7f.hex_d7.Thm_GlobalTheory_CompanionTheory_FcConcT_rd_congr
-- name    : GlobalTheory.CompanionTheory.FcConcT.rd_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:09:17.068174+00:00
-- url     : https://prove2.me/theorems/7fd75427-4213-4be8-b219-8d818fc80505
-- title:
--   Fc Conc T: rd congr
-- statement:
--   The Fc Conc T construction uses the rd congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L107-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L107-L112

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureOperatorFacts
import Definitions.hex_b0.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcConcT
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.FcCls
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
omit [MeasurableSpace (G n)] [BorelSpace (G n)]

theorem GlobalTheory.CompanionTheory.FcConcT.rd_congr {f f' : Mat n → V} (h : ∀ g ∈ GLs n, f g = f' g) (X : Mat n) :
    ∀ g ∈ GLs n, Rd X f g = Rd X f' g := by sorry
