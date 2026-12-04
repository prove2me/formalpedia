-- Prove2me | Theorems.hex_5a.hex_37.Thm_rogozinStableOvershootMarginalIntegralV1
-- name    : rogozinStableOvershootMarginalIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:35:37.023062+00:00
-- url     : https://prove2.me/theorems/5a37c2eb-5ccd-5233-87f1-d7f5563fb0fd
-- title:
--   rogozinStableOvershootMarginalIntegralV1
-- statement:
--   Automatically extracted helper theorem rogozinStableOvershootMarginalIntegralV1 from oversized parent candidate 86a583f8c77650894f2935bd2027b5625ecffc635aff3e67951e62988ba2516f.
-- source:
--   candidate-decomposition:bd01dd12-41ee-50cb-93e9-6e9bbb5fb832:86a583f8c77650894f2935bd2027b5625ecffc635aff3e67951e62988ba2516f

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
open MeasureTheory Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch07
open Set Kyprianou.Ch07

theorem rogozinStableOvershootMarginalIntegralV1 (p a y : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (ha : 0 < a) (hy : 0 ≤ y) :
    (∫⁻ t in Ioc (0:ℝ) y, ∫⁻ s in Ioc (0:ℝ) a, ENNReal.ofReal
      (p * Real.sin (Real.pi*p) / Real.pi * (a-s) ^ (p-1) * (s+t) ^ (-p-1))) =
    ENNReal.ofReal (rogozinPhi p (y/a)) := by sorry
