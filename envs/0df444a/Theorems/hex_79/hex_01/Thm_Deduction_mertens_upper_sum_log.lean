-- Prove2me | Theorems.hex_79.hex_01.Thm_Deduction_mertens_upper_sum_log
-- name    : Deduction.mertens_upper_sum_log
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:04:43.624774+00:00
-- url     : https://prove2.me/theorems/79017903-5ca7-4d4b-bc3b-af3ecc81935f
-- title:
--   Deduction: mertens upper sum log
-- statement:
--   The Deduction construction uses the mertens upper sum log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/mertensUpper.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/mertensUpper.lean#L9-L23

import Definitions.hex_d9.hex_2f.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauZeroFreeCriterion
import Definitions.hex_1d.hex_91.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_mertensUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory Set Filter Topology
noncomputable section
open Deduction

theorem Deduction.mertens_upper_sum_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioc 0 N, Real.log n ≤ N * Real.log N - N + 1 + Real.log N := by sorry
