-- Prove2me | Theorems.hex_ae.hex_20.Thm_SoberonConvexBody_grunbaum_counterexample
-- name    : SoberonConvexBody.grunbaum_counterexample
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:19.675421+00:00
-- url     : https://prove2.me/theorems/ae20fb29-03c4-494e-877c-b9da80f597c7
-- title:
--   Soberon Convex Body: grunbaum counterexample
-- statement:
--   Literal statement of Grünbaum's counterexample.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/Solution.lean#L17-L32
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/Solution.lean#L17-L32

import Definitions.hex_2d.hex_b3.Def_SoberonConvexBody_ComparatorBridge
import Definitions.hex_39.hex_8a.Def_SoberonConvexBody_Solution
set_option autoImplicit true
noncomputable section
open Set Real MeasureTheory
open SoberonConvexBody

theorem SoberonConvexBody.grunbaum_counterexample :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin 4)),
      (interior (K : Set (EuclideanSpace ℝ (Fin 4)))).Nonempty ∧
      ¬ ∃ (u : Fin 4 → EuclideanSpace ℝ (Fin 4)) (t : Fin 4 → ℝ),
          ∀ s : Fin 4 → Bool,
            volume.real
                ((K : Set (EuclideanSpace ℝ (Fin 4))) ∩
                  {x : EuclideanSpace ℝ (Fin 4) |
                    ∀ i,
                      if s i then
                        t i ≤ inner ℝ x (u i)
                      else
                        inner ℝ x (u i) < t i}) =
              volume.real (K : Set (EuclideanSpace ℝ (Fin 4))) / 16 := by sorry
