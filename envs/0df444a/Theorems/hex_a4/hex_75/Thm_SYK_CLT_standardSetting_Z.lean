-- Prove2me | Theorems.hex_a4.hex_75.Thm_SYK_CLT_standardSetting_Z
-- name    : SYK.CLT.standardSetting_Z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:35.148134+00:00
-- url     : https://prove2.me/theorems/a475e247-86c5-5344-8984-81d3c35b7b0e
-- title:
--   CLT: standard Setting Z
-- statement:
--   The concrete `Z` has the manuscript's normalized trace, Hamiltonian
--   scale, and negative Gibbs exponent, by `partitionFunction_standard`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/StandardModel.lean#L62-L71
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/StandardModel.lean#L62-L71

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

theorem SYK.CLT.standardSetting_Z {q : ℕ} (hq : Even q) (hq4 : 4 ≤ q)
    (β : ℝ) (n : ℕ) (g : CouplingSpace (q + 2 * n) q) :
    (standardSetting q hq hq4).Z β n g =
      (((2 : ℂ) ^ ((q + 2 * n) / 2))⁻¹ *
        SYK.partitionFunction (β : ℂ)
          (normalizedHamiltonian ((standardSetting q hq hq4).params n)
            ((standardSetting q hq hq4).majorana n) g)).re := by sorry
