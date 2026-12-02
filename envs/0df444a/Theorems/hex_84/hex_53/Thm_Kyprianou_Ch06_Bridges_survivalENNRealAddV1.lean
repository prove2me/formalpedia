-- Prove2me | Theorems.hex_84.hex_53.Thm_Kyprianou_Ch06_Bridges_survivalENNRealAddV1
-- name    : Kyprianou.Ch06.Bridges.survivalENNRealAddV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T14:15:11.065311+00:00
-- url     : https://prove2.me/theorems/84535ff9-7361-5420-a13e-ec22cc44f653
-- title:
--   Tiny: ENNReal survival semigroup identity
-- statement:
--   ENNReal survival semigroup identity for Theorem 6.15 regeneration composition.
-- source:
--   Kyprianou (2006), Theorem 6.15 survival factorisation; tiny ENNReal multiplicative helper for strict-tail regeneration composition.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open Real MeasureTheory
open scoped ENNReal

namespace Kyprianou.Ch06.Bridges

theorem survivalENNRealAddV1
    (q s t : Real) (hq : 0 <= q) (hs : 0 <= s) (ht : 0 <= t) : ENNReal.ofReal (Real.exp (-q * (s + t))) = ENNReal.ofReal (Real.exp (-q * s)) * ENNReal.ofReal (Real.exp (-q * t)) := by
  sorry

end Kyprianou.Ch06.Bridges
