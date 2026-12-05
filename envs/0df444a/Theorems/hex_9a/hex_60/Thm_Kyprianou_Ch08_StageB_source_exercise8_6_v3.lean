-- Prove2me | Theorems.hex_9a.hex_60.Thm_Kyprianou_Ch08_StageB_source_exercise8_6_v3
-- name    : Kyprianou.Ch08.StageB.source_exercise8_6_v3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:22:26.418323+00:00
-- url     : https://prove2.me/theorems/9a607dcc-8bce-55ea-9867-4c6e388898ae
-- title:
--   Exercise 8.6: downward creeping
-- statement:
--   For a spectrally negative Lévy process with the stated Laplace exponent and scale functions, if there is no Gaussian part then the downward exit probability at the barrier is zero for every level strictly below the starting point. With a Gaussian part, at any nonpositive level this probability is the Gaussian variance divided by two, times the right derivative of the zero-scale function at the reflected level minus the product of the positive-root parameter and the scale-function value there. The non-Gaussian claim excludes the starting point: for a process regular downwards, the strict entrance time there is zero.
-- source:
--   Kyprianou (2006), Chapter 8, Exercise 8.6. The pure-jump assertion is corrected to strict negative levels.

import Definitions.hex_74.hex_95.Def_Kyprianou_Ch08_Exercise86_v3
set_option autoImplicit false
open Kyprianou.Ch08.StageB

theorem Kyprianou.Ch08.StageB.source_exercise8_6_v3 : sourceCertificate_exercise8_6_v3 := by
  sorry
