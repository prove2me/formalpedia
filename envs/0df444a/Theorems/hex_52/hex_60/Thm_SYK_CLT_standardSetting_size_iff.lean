-- Prove2me | Theorems.hex_52.hex_60.Thm_SYK_CLT_standardSetting_size_iff
-- name    : SYK.CLT.standardSetting_size_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:30.665534+00:00
-- url     : https://prove2.me/theorems/526066eb-f48b-53a1-9db0-55131113ff0c
-- title:
--   CLT: standard Setting size iff
-- statement:
--   The indexing covers all even `N ≥ q`, rather than a proper subsequence.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/StandardModel.lean#L43-L58
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/StandardModel.lean#L43-L58

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_5a.hex_b4.Def_SYK_Model_StandardRepresentation
public import Definitions.hex_29.hex_f0.Def_SYK_CLT_Main
public import Definitions.hex_d7.hex_2f.Def_SYK_CLT_Normalization
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_0b.hex_54.Def_SYK_CLT_StandardModel
set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT

theorem SYK.CLT.standardSetting_size_iff {q : ℕ} (hq : Even q) (hq4 : 4 ≤ q) (N : ℕ) :
    (∃! n, (standardSetting q hq hq4).N n = N) ↔ Even N ∧ q ≤ N := by sorry
