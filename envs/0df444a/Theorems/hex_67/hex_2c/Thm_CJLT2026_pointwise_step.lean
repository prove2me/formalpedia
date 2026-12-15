-- Prove2me | Theorems.hex_67.hex_2c.Thm_CJLT2026_pointwise_step
-- name    : CJLT2026.pointwise_step
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T19:23:49.792666+00:00
-- url     : https://prove2.me/theorems/672c8e31-98a5-53fe-a42f-0709e05a7ff7
-- title:
--   Pointwise step: key inequality plus AM-GM
-- statement:
--   For y in [0, 1], d > 0 and g > 0: y (g - y/d) / g <= Phi(y) + (-PhiDeriv(y)) g d. With y = B(b), d = B'(b), g = v - b this is the displayed chain in the proof of Lemma 2.
-- source:
--   Z. Chen, Y. Jin, P. Lu and Z. G. Tang, The Price of Anarchy for First-Price Auctions: A Short Proof of the 1 - 1/e^2 Lower Bound, arXiv:2612.20236 (2026), Proof of Lemma 2 (displayed chain)

import Definitions.hex_92.hex_67.Def_CJLT2026_Defs
import Mathlib

namespace CJLT2026

open Real MeasureTheory

theorem pointwise_step (y d g : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hd : 0 < d) (hg : 0 < g) :
    y * (g - y / d) / g ≤ Phi y + (-PhiDeriv y) * (g * d) := by
  sorry

end CJLT2026
