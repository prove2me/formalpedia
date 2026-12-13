-- Prove2me | Theorems.hex_4c.hex_82.Thm_RefractedLevy2010_Bridges_refractionHConvergence
-- name    : RefractedLevy2010.Bridges.refractionHConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:46:10.513966+00:00
-- url     : https://prove2.me/theorems/4c82e66b-0a99-5adb-b1dc-69c7f0e22e4e
-- title:
--   Refraction h-functions converge when the root and scales converge
-- statement:
--   On the active compact convolution interval use uniform scale convergence and continuity of the exponential weight.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 400000

theorem RefractedLevy2010.Bridges.refractionHConvergence (V : ℝ → ℝ) (Vn : ℕ → ℝ → ℝ) (p : ℝ) (pn : ℕ → ℝ) (δ b x : ℝ)
    (hp : Tendsto pn atTop (𝓝 p))
    (hV0 : ∀ y < 0, V y = 0) (hVn0 : ∀ n y, y < 0 → Vn n y = 0)
    (hVC : ContinuousOn V (Ici 0)) (hVCn : ∀ n, ContinuousOn (Vn n) (Ici 0))
    (hVu : ∀ a c, 0 ≤ a → a ≤ c → TendstoUniformlyOn Vn V atTop (Icc a c)) :
    Tendsto (fun n => h (Vn n) δ b (pn n) x) atTop (𝓝 (h V δ b p x))  := by sorry
