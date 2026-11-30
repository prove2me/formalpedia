-- Prove2me | Theorems.hex_4f.hex_e9.Thm_ConnesGreen_actual_physical_test_norm
-- name    : ConnesGreen.actual_physical_test_norm
-- status  : Proved
-- author  : @waitingintime
-- created : 2026-10-07T07:07:40.138956+00:00
-- url     : https://prove2.me/theorems/4fe90a41-6853-4bd5-bc89-4a1e6e3997bb
-- title:
--   Original physical source norm equals global Dirichlet test energy
-- statement:
--   For $t>0$ and an original smooth test $g$ supported inside $(-t,t)$, the original source representative of $Lg$ satisfies $\|\operatorname{sourceEmbed}_t(Lg)\|^2=\int_{\mathbb R}|g^\prime(x)|^2\,dx+\tfrac14\int_{\mathbb R}|g(x)|^2\,dx$. Thus its physical norm is independent of any enclosing support window. This is the certified original Green quotient carrier and original Dirichlet metric, with no new metric, carrier replacement or extra norm premise.
-- source:
--   monocap-tech/weil native base b019d40205680f9761a4b0a80cbcad56ee1b606b; exact new sources Screening/MarkerMargin.lean and Connes/CanonicalGreenMarkerMargin.lean in Connes_Weil_Uniform_Marker_Margin.zip. Explicit reductions, not unconditional arithmetic marker positivity or RH.
--
--   Literature/source audit addendum (2026-10-11; COR-11): Exact native software custody, independently verified from retained local Git objects: monocap-tech/weil 5999649ed66d79a903f2d0dceca4a8c37093fe71, WeilDefect/Connes/CanonicalGreenMarkerMargin.lean, SHA256 d7f3262eb5f2c58a0c587c40ad95a0f0296ad6001deca01996795dc386df6b4a. Public availability of these historical pins has not been checked; this addendum verifies local source bytes and preserves the original source ancestry.

import Definitions.hex_12.hex_8e.Def_ConnesGreen_canonical_model
open Complex MeasureTheory ConnesRZ ConnesRZFrontier ConnesGreen WeilDefect WeilDefect.ConnesNative
open scoped InnerProductSpace

theorem ConnesGreen.actual_physical_test_norm (t : ℝ) (ht : 0 < t)
    (g : ℝ → ℂ) (hg : SupportedTest t g) :
    ‖sourceEmbed t (problemOneL g)‖ ^ 2 =
      (∫ x : ℝ, ‖iteratedDeriv 1 g x‖ ^ 2) +
      (1 / 4 : ℝ) * (∫ x : ℝ, ‖g x‖ ^ 2) := by sorry
