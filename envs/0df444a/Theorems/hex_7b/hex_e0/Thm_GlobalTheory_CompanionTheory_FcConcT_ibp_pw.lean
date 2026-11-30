-- Prove2me | Theorems.hex_7b.hex_e0.Thm_GlobalTheory_CompanionTheory_FcConcT_ibp_pw
-- name    : GlobalTheory.CompanionTheory.FcConcT.ibp_pw
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:55:28.475133+00:00
-- url     : https://prove2.me/theorems/7be0c46f-9feb-5809-a01b-9566be4672d5
-- title:
--   Fc Conc T: ibp pw
-- statement:
--   The Fc Conc T construction uses the ibp pw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L170-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L170-L181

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

theorem GlobalTheory.CompanionTheory.FcConcT.ibp_pw (hLg : LgFacts) (hU : Unimod) (hR : RCalc) (hOps : SobOps) (hIbp : IbpSob)
    {f f' : Mat n → V} (hf : Sob μ f) (hf' : Sob μ f') (b : Bool) (a c : Fin n) :
    ⟪cls μ (Rw (pw b a c) f), cls μ f'⟫_ℂ = ⟪cls μ f, cls μ (Rw (pw b c a) f')⟫_ℂ := by sorry
