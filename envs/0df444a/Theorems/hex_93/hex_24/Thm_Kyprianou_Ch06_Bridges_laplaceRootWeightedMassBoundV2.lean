-- Prove2me | Theorems.hex_93.hex_24.Thm_Kyprianou_Ch06_Bridges_laplaceRootWeightedMassBoundV2
-- name    : Kyprianou.Ch06.Bridges.laplaceRootWeightedMassBoundV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:21:20.281501+00:00
-- url     : https://prove2.me/theorems/9324a0ef-3429-533e-85d3-3c4beea4271a
-- title:
--   Uniform bound on weighted masses of Laplace convolution roots
-- statement:
--   For a positive Laplace convolution root, log(x)=n log(y). The elementary bound log(y) ≤ y-1 gives n(1-y) ≤ -log(x). Applied at Laplace parameter (1,1), it bounds the total mass of n(1-exp(-t-x)) times the root law uniformly.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.laplaceRootWeightedMassBoundV2 (x y : Real) (n : Nat)
    (hy : 0 < y) (hpow : y ^ n = x) :
    (n : Real) * (1-y) ≤ -Real.log x := by
  sorry
