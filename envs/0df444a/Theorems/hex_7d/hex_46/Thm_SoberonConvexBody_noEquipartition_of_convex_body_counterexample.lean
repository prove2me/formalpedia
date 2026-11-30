-- Prove2me | Theorems.hex_7d.hex_46.Thm_SoberonConvexBody_noEquipartition_of_convex_body_counterexample
-- name    : SoberonConvexBody.noEquipartition_of_convex_body_counterexample
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:14:31.205495+00:00
-- url     : https://prove2.me/theorems/7d46861d-50b2-52c8-a831-8acbba333977
-- title:
--   Soberon Convex Body: no Equipartition of convex body counterexample
-- statement:
--   The Soberon Convex Body construction uses the no Equipartition of convex body counterexample property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ComparatorBridge.lean#L116-L178
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ComparatorBridge.lean#L116-L178

import Definitions.hex_30.hex_c9.Def_SoberonConvexBody_Main
import Definitions.hex_2d.hex_b3.Def_SoberonConvexBody_ComparatorBridge
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.noEquipartition_of_convex_body_counterexample
    (K : ConvexBody E4) (hKint : (interior (K : Set E4)).Nonempty)
    (hno : NoEquipartition (K : Set E4))
    (u : Fin 4 → E4) (t : Fin 4 → ℝ) :
    ¬ (∀ s : Fin 4 → Bool,
        volume.real ((K : Set E4) ∩
          {x | ∀ i, if s i = true then t i ≤ inner ℝ x (u i)
                    else inner ℝ x (u i) < t i}) =
          volume.real (K : Set E4) / 16) := by sorry
