-- Prove2me | Theorems.hex_d9.hex_98.Thm_GlobalTheory_ChernWeight_sum_reindex
-- name    : GlobalTheory.ChernWeight.sum_reindex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:01:55.359707+00:00
-- url     : https://prove2.me/theorems/d998ac1f-e7ab-562d-a90e-f581651c548a
-- title:
--   Chern Weight: sum reindex
-- statement:
--   The Chern Weight construction uses the sum reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureAllFormula.lean#L62-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureAllFormula.lean#L62-L86

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_07.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureAllFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open Filter Topology
open GlobalTheory GlobalTheory.ChernWeight
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ}

theorem GlobalTheory.ChernWeight.sum_reindex (kap : ℂ) (lam : Fin n → ℝ) (c : Fin n → ℂ) (θ : Fin n → Fin n → ℂ) :
    -(kap * ∑ i, ((-lam i : ℝ) : ℂ) *
        -(c i - ∑ l ∈ Finset.Ioi i, θ l i + ∑ l ∈ Finset.Iio i, θ i l)) =
      kap * ∑ i, ∑ l ∈ Finset.Ioi i, ((lam i - lam l : ℝ) : ℂ) * θ l i +
        -(kap * ∑ i, (lam i : ℂ) * c i) := by sorry
