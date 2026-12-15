-- Prove2me | Theorems.hex_a1.hex_85.Thm_Noncomputability_Advances_valid_re
-- name    : Noncomputability.Advances.valid_re
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:14:48.180805+00:00
-- url     : https://prove2.me/theorems/a1859221-5f06-579e-9870-657c87289130
-- title:
--   Recognition of valid real rational Choi descriptions
-- statement:
--   A proposed channel description $s$ consists of two natural numbers and a nested list of real fractions intended as the entries of an unnormalized Choi matrix. The set of valid descriptions
--
--   $$
--   \{s\mid \text{some finite-dimensional quantum channel has description }s\}
--   $$
--
--   is computably enumerable.
--
--   This ensures that malformed inputs can be excluded when defining threshold sets on all finite codes.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section I, lines 137–151, and Section II, rational dilation, lines 474–488.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability

theorem Noncomputability.Advances.valid_re : REPred (fun s : MatrixCode => ∃ T, Encodes s T) := by sorry
