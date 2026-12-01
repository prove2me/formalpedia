-- Prove2me | Theorems.hex_ce.hex_77.Thm_GreedyUniformity_binomialAverageQ_mono_on_range
-- name    : GreedyUniformity.binomialAverageQ_mono_on_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:40:27.471195+00:00
-- url     : https://prove2.me/theorems/ce77e06e-34b1-58af-b292-d04d598db37b
-- title:
--   Greedy Uniformity: binomial Average Q mono on range
-- statement:
--   The Greedy Uniformity construction uses the binomial Average Q mono on range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L125-L137
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L125-L137

module
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.binomialAverageQ_mono_on_range
    {k : ℕ} {f g : ℕ → ℚ}
    (hfg : ∀ j ≤ k, f j ≤ g j) :
    binomialAverageQ k f ≤ binomialAverageQ k g := by sorry
