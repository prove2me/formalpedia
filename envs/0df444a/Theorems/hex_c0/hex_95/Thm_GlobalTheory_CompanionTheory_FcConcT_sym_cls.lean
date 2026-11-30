-- Prove2me | Theorems.hex_c0.hex_95.Thm_GlobalTheory_CompanionTheory_FcConcT_sym_cls
-- name    : GlobalTheory.CompanionTheory.FcConcT.sym_cls
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:55:21.435+00:00
-- url     : https://prove2.me/theorems/c095bc37-61b8-5b0a-a39c-34aed04a86ab
-- title:
--   Fc Conc T: sym cls
-- statement:
--   The Fc Conc T construction uses the sym cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L183-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L183-L189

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

theorem GlobalTheory.CompanionTheory.FcConcT.sym_cls (hLg : LgFacts) (hU : Unimod) (hR : RCalc) (hOps : SobOps) (hOm : OmFormula)
    (hIbp : IbpSob) {f f' : Mat n → V} (hf : Sob μ f) (hf' : Sob μ f') :
    ⟪cls μ (Om f), cls μ f'⟫_ℂ = ⟪cls μ f, cls μ (Om f')⟫_ℂ := by sorry
