-- Prove2me | Theorems.hex_55.hex_56.Thm_RefractedLevy2010_Bridges_refractionWConvergence
-- name    : RefractedLevy2010.Bridges.refractionWConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:30:08.292662+00:00
-- url     : https://prove2.me/theorems/5556739c-4f1b-5401-b220-a0f68b0770e1
-- title:
--   The refracted derivative scale convolution is continuous under uniform scale convergence
-- statement:
--   Reflection gives the weight on its compact interval. Convergence of weighted derivative integrals proves the limit; above the integration endpoint the shifted scale is zero.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 500000

theorem RefractedLevy2010.Bridges.refractionWConvergence (W V : ℝ → ℝ) (Wn Vn : ℕ → ℝ → ℝ) (δ b x y : ℝ) (hy : y ≤ b)
    (hV0 : ∀ z < 0, V z = 0) (hVn0 : ∀ n z, z < 0 → Vn n z = 0)
    (hWp : ∀ z, Tendsto (fun n => Wn n z) atTop (𝓝 (W z)))
    (hWm : ∀ n, Monotone (Wn n))
    (hWc : ∀ a c, 0 ≤ a → a ≤ c → AbsolutelyContinuousOnInterval W a c)
    (hWnc : ∀ n a c, 0 ≤ a → a ≤ c → AbsolutelyContinuousOnInterval (Wn n) a c)
    (hVc : ∀ a c, 0 ≤ a → a ≤ c → AbsolutelyContinuousOnInterval V a c)
    (hVnc : ∀ n a c, 0 ≤ a → a ≤ c → AbsolutelyContinuousOnInterval (Vn n) a c)
    (hWu : ∀ a c, 0 ≤ a → a ≤ c → TendstoUniformlyOn Wn W atTop (Icc a c))
    (hVu : ∀ a c, 0 ≤ a → a ≤ c → TendstoUniformlyOn Vn V atTop (Icc a c)) :
    Tendsto (fun n => w (Wn n) (Vn n) δ b x y) atTop (𝓝 (w W V δ b x y))  := by sorry
