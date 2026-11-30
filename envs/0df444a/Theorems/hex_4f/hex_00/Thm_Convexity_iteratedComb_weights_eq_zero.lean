-- Prove2me | Theorems.hex_4f.hex_00.Thm_Convexity_iteratedComb_weights_eq_zero
-- name    : Convexity.iteratedComb_weights_eq_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:15:08.300993+00:00
-- url     : https://prove2.me/theorems/4f00ff54-7964-41b9-ba38-915afbcf94e5
-- title:
--   Convexity: iterated Comb weights eq zero
-- statement:
--   The source theorem `Convexity.iteratedComb_weights_eq_zero` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ConvexWeights.lean#L32-L44

import Definitions.hex_e5.hex_81.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F000


/-
# Lemmas on StdSimplex
-/


variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

open Convexity

open StdSimplex

theorem Convexity.iteratedComb_weights_eq_zero {cw : ℕ → ℕ → StdSimplex R ℕ}
    (hcw : ∀ k n, ∀ m < n, (cw k n).weights m = 0) (k : ℕ) :
    ∀ n, ∀ m < n, (iteratedComb cw k n).weights m = 0 := by sorry
