-- Prove2me | Theorems.hex_ce.hex_e1.Thm_GreedyUniformity_binomialAverageQ_const_mul
-- name    : GreedyUniformity.binomialAverageQ_const_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:07:27.875349+00:00
-- url     : https://prove2.me/theorems/cee1b29b-ca13-529d-a304-4dc039961f21
-- title:
--   Greedy Uniformity: binomial Average Q const mul
-- statement:
--   The Greedy Uniformity construction uses the binomial Average Q const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBiasFormula.lean#L72-L87
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBiasFormula.lean#L72-L87

module
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.binomialAverageQ_const_mul
    (k : ℕ) (c : ℚ) (f : ℕ → ℚ) :
    binomialAverageQ k (fun j => c * f j) =
      c * binomialAverageQ k f := by sorry
