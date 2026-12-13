-- Prove2me | Theorems.hex_8f.hex_7b.Thm_RefractedLevy2010_Bridges_translatedScaleNumeratorLimit
-- name    : RefractedLevy2010.Bridges.translatedScaleNumeratorLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:21:19.66223+00:00
-- url     : https://prove2.me/theorems/8f7bc4e3-4387-59b2-bd45-0114cebe20bd
-- title:
--   Normalized translated refracted scale tends to the h-function
-- statement:
--   Translate the convolution and use compact integration by parts for the normalized scale derivative.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology
noncomputable section
set_option maxHeartbeats 750000

theorem RefractedLevy2010.Bridges.translatedScaleNumeratorLimit (W V : ℝ → ℝ) (δ b x p : ℝ)
    (Wn : ℕ → ℝ) (hWpos : ∀ n, 0 < W (Wn n)) (hWmon : Monotone W)
    (hWc : b ≤ x → ∀ n, AbsolutelyContinuousOnInterval W (Wn n+b) (Wn n+x))
    (hV0 : ∀ z < 0, V z = 0)
    (hVc : b ≤ x → AbsolutelyContinuousOnInterval V 0 (x-b))
    (hPt : ∀ z, Tendsto (fun n => W (Wn n+z)/W (Wn n)) atTop (𝓝 (Real.exp (p*z))))
    (hU : TendstoUniformlyOn (fun n z => W (Wn n+z)/W (Wn n))
      (fun z => Real.exp (p*z)) atTop (Icc b x)) :
    Tendsto (fun n => w W V δ (b+Wn n) (x+Wn n) 0/W (Wn n)) atTop (𝓝 (h V δ b p x))  := by sorry
