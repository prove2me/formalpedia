-- Prove2me | Theorems.hex_a1.hex_00.Thm_BroughanRH_yoshidaEven
-- name    : BroughanRH.yoshidaEven
-- status  : Proved
-- author  : @liuyao
-- created : 2026-11-23T04:27:45.575814+00:00
-- url     : https://prove2.me/theorems/a100b842-8e75-40d1-b649-118097701d30
-- title:
--   Yoshida’s positivity on even tests
-- statement:
--   The Weil quadratic form is nonnegative on every even smooth, compactly supported complex test function. [Source](https://prove2.me/theorems/22770c57-ee68-4a0c-96e7-e0ef164a79f9).
-- source:
--   Kevin Broughan, Equivalents of the Riemann Hypothesis, II Thm. 11.3. https://www.cambridge.org/core/books/equivalents-of-the-riemann-hypothesis/095D9AC2C5E0A74FF24389AD0D9BD458

import Mathlib
import Definitions.hex_1b.hex_a7.Def_ConnesRZ_weil_defs

namespace BroughanRH

theorem yoshidaEven :
    ∀ f : ℝ → ℂ, ConnesRZ.IsTest f → (∀ x : ℝ, f (-x) = f x) → 0 ≤ (ConnesRZ.weilDistribution (ConnesRZ.conv f (ConnesRZ.starInv f))).re := by sorry

end BroughanRH
