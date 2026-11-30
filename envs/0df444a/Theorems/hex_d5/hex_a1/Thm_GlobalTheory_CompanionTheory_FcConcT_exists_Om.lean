-- Prove2me | Theorems.hex_d5.hex_a1.Thm_GlobalTheory_CompanionTheory_FcConcT_exists_Om
-- name    : GlobalTheory.CompanionTheory.FcConcT.exists_Om
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:55:29.460457+00:00
-- url     : https://prove2.me/theorems/d5a19d62-adbc-502c-ba2f-2212660c71ec
-- title:
--   Fc Conc T: exists Om
-- statement:
--   The Fc Conc T construction uses the exists Om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L218-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L218-L260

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

theorem GlobalTheory.CompanionTheory.FcConcT.exists_Om (hLg : LgFacts) (hU : Unimod) (hR : RCalc) (hOps : SobOps) (hCpt : CptSob)
    (hOm : OmFormula) :
    ∃ Ω : Msob μ V →ₗ[ℂ] Msob μ V, ∀ (f : Mat n → V) (hf : cls μ f ∈ Msob μ V), Sob μ f →
      (Ω ⟨cls μ f, hf⟩ : Lp V 2 μ) = cls μ (Om f) := by sorry
