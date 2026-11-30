-- Prove2me | Theorems.hex_d5.hex_03.Thm_Convexity_iConvexComb_sum_smul
-- name    : Convexity.iConvexComb_sum_smul
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:15:03.737646+00:00
-- url     : https://prove2.me/theorems/d5034bcc-5a2e-4d73-9188-3638d01c6bc7
-- title:
--   Convexity: i Convex Comb sum smul
-- statement:
--   The source theorem `Convexity.iConvexComb_sum_smul` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ConvexWeights.lean#L46-L58

import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic


/-
# Lemmas on StdSimplex
-/


variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

open Convexity

open StdSimplex

theorem Convexity.iConvexComb_sum_smul {E : Type*} (a : StdSimplex R M) (b : M → StdSimplex R N) (f : N → E)
    [AddCommGroup E] [Module R E] [IsDomain R] :
    (iConvexComb a b).weights.sum (fun m cwm ↦ cwm • f m) =
  a.weights.sum (fun i wi ↦ wi • (b i).weights.sum (fun m bm ↦ bm • f m)) := by sorry
