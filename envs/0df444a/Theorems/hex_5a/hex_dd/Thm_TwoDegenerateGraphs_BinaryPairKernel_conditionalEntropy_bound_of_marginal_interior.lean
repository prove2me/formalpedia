-- Prove2me | Theorems.hex_5a.hex_dd.Thm_TwoDegenerateGraphs_BinaryPairKernel_conditionalEntropy_bound_of_marginal_interior
-- name    : TwoDegenerateGraphs.BinaryPairKernel.conditionalEntropy_bound_of_marginal_interior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:40.031605+00:00
-- url     : https://prove2.me/theorems/5add8552-d661-4079-81ca-23e1a683bea2
-- title:
--   TwoDegenerateGraphs.BinaryPairKernel.conditionalEntropy_bound_of_marginal_interior
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | CompactnessAndDegeneracy | external Lean 4.33.1 validation; bundle SHA256 86bc545d4a19897e327d6a4e4f158eea1a7dff6ffc50a29b8e2a28c393e047b3

import Mathlib
import Definitions.hex_da.hex_d1.Def_CompactnessAndDegeneracy
set_option autoImplicit true
open TwoDegenerateGraphs
open Filter Finset SimpleGraph
open scoped Topology
open TwoDegenerateGraphs.BinaryPairKernel

theorem TwoDegenerateGraphs.BinaryPairKernel.conditionalEntropy_bound_of_marginal_interior
    (kernel : BinaryPairKernel)
    (hmarginal_zero : 0 < kernel.childMarginal)
    (hmarginal_one : kernel.childMarginal < 1) :
    kernel.conditionalEntropy ≤
      kappa + logTwo 3 * kernel.averageDisagreement +
        (binaryEntropy kernel.childMarginal -
          binaryEntropy kernel.parentProbability) / 2 := by sorry
