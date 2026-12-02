-- Prove2me | Theorems.hex_b2.hex_75.Thm_Kyprianou_Ch01_purePMFConvolution
-- name    : Kyprianou.Ch01.purePMFConvolution
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T10:47:02.33542+00:00
-- url     : https://prove2.me/theorems/b275c3e6-919d-5435-b6c0-60007d42d3eb
-- title:
--   Dirac masses convolve under addition
-- statement:
--   The Dirac mass at a+b equals the monadic convolution of the Dirac masses at a and at b.

import Mathlib
open MeasureTheory ProbabilityTheory
set_option autoImplicit false

theorem Kyprianou.Ch01.purePMFConvolution (a b k : ℕ) : (PMF.pure (a + b)) k = ((PMF.pure a).bind (fun n => (PMF.pure b).map (fun m => n + m))) k := by sorry
