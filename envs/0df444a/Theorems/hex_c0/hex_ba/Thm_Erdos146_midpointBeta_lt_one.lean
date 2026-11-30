-- Prove2me | Theorems.hex_c0.hex_ba.Thm_Erdos146_midpointBeta_lt_one
-- name    : Erdos146.midpointBeta_lt_one
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-08-04T04:43:03.866373+00:00
-- url     : https://prove2.me/theorems/c0ba095c-0e5c-40d1-9ee3-e754bcfd34d9
-- title:
--   The chosen exponent is below one
-- statement:
--   Verification that the parameters of Section 6 exist. The construction needs a Hamming radius $\tau \in (0, 1/2)$ and a sampling exponent $\beta$ with $A(\tau) < \beta < C(\tau)$, where $A(\tau) = \kappa + \tau\log_2 3$ and $C(\tau) = 2h(\tau) - 1$; the source verifies at the end of Section 6 that such parameters exist. The exponent $\beta$ chosen at the midpoint of the window satisfies $\beta < 1$.
-- source:
--   https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L11545-L11546

import Definitions.hex_f1.hex_3e.Def_erdos146_core2
import Mathlib.Data.Real.Basic

open Erdos146
open Filter Finset SimpleGraph
open scoped Topology

theorem Erdos146.midpointBeta_lt_one : midpointBeta < 1 := by sorry
