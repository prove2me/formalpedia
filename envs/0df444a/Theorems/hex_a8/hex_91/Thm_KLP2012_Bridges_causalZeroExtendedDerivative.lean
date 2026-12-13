-- Prove2me | Theorems.hex_a8.hex_91.Thm_KLP2012_Bridges_causalZeroExtendedDerivative
-- name    : KLP2012.Bridges.causalZeroExtendedDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:52:05.719127+00:00
-- url     : https://prove2.me/theorems/a8914896-1e02-5019-9075-9fd1792d0d20
-- title:
--   Differentiate the causal kernel with zero extension
-- statement:
--   A locally continuous causal kernel and a smooth function vanishing at zero allow differentiation under the integral; the moving-endpoint term vanishes.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section

theorem KLP2012.Bridges.causalZeroExtendedDerivative (K G D : ℝ → ℝ) (hKm : Measurable K) (hKn : ∀ x,0≤K x)
    (hKmon : MonotoneOn K (Ici 0)) (hGm : Measurable G) (hDm : Measurable D)
    (h0 : ∀ y≤0,G y=0) (hD0 : ∀ y<0,D y=0)
    (hLip : ∀ t>0,∃ C : ℝ≥0,LipschitzOnWith C G (Iic t))
    (hD : ∀ t>0,HasDerivAt G (D t) t) (x : ℝ) :
    HasDerivAt (fun a=>∫ y in Ioi (0:ℝ), K y*G (a-y))
      (∫ y in Ioi (0:ℝ),K y*D (x-y)) x  := by sorry
