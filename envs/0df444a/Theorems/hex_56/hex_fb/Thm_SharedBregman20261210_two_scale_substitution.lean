-- Prove2me | Theorems.hex_56.hex_fb.Thm_SharedBregman20261210_two_scale_substitution
-- name    : SharedBregman20261210.two_scale_substitution
-- status  : Proved
-- author  : @Somehow
-- created : 2026-12-10T10:34:00.78374+00:00
-- url     : https://prove2.me/theorems/56fbf4f8-c985-5a54-aa7f-6bf48c5b3a12
-- title:
--   Reduction of the two-scale threshold to the general center criterion
-- statement:
--   Assume the interior-worst-state one-scale criterion for finite positive entropy mixtures. For two fixed scales $0<a<b<1$ and a mixing-weight interval $[1/2-\delta,1/2+\delta]$, the criterion implies that a single-scale design attains the optimal shared rate exactly when $\delta\ge(b-a)/(2(2-a-b))$, provided the scale-gap ratio has an interior maximizer. The midpoint always attains the optimal rate with two scale terms. This reduction includes the zero-width case.
-- source:
--   Exact Minimax Geometry and Stepsize Design for Scalar Bregman Proximal Gradient, v7 (10 December 2026). Contribution 3. Author proof note, Section 3, eqs. (7)–(8) and derivation of the closed-form threshold (10 December 2026).

import Definitions.hex_a0.hex_2d.Def_SharedBregman20261210_Curvature

open SharedBregman20261210

theorem SharedBregman20261210.two_scale_substitution :
    InteriorCriterion → TwoScaleThreshold := by sorry
