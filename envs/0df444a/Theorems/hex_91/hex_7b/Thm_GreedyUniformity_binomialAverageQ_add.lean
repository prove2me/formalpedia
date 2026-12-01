-- Prove2me | Theorems.hex_91.hex_7b.Thm_GreedyUniformity_binomialAverageQ_add
-- name    : GreedyUniformity.binomialAverageQ_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:08:52.417574+00:00
-- url     : https://prove2.me/theorems/917bb265-7bf6-5d5b-9981-d3b6cad94572
-- title:
--   Greedy Uniformity: binomial Average Q add
-- statement:
--   The Greedy Uniformity construction uses the binomial Average Q add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBiasFormula.lean#L54-L61
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBiasFormula.lean#L54-L61

module
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.binomialAverageQ_add
    (k : ℕ) (f g : ℕ → ℚ) :
    binomialAverageQ k (fun j => f j + g j) =
      binomialAverageQ k f + binomialAverageQ k g := by sorry
