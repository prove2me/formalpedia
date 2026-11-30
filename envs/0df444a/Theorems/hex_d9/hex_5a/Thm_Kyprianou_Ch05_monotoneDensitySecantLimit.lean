-- Prove2me | Theorems.hex_d9.hex_5a.Thm_Kyprianou_Ch05_monotoneDensitySecantLimit
-- name    : Kyprianou.Ch05.monotoneDensitySecantLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:27:25.953052+00:00
-- url     : https://prove2.me/theorems/d95a58a5-bd7c-439b-a866-fbf3e3bf8a93
-- title:
--   Two secant limits approaching the derivative squeeze a normalised density
-- statement:
--   Two secant limits approaching the derivative squeeze a normalised density
-- source:
--   Kyprianou (2006), Theorem 5.14, secant proof.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.monotoneDensitySecantLimit
    {I : Type} (l : Filter I) (g : I → Real)
    (A B : Real → I → Real) (rho : Real)
    (hA : ∀ a : Real, 0 < a → a < 1 →
      Tendsto (A a) l (nhds ((1-a^rho)/(1-a))))
    (hB : ∀ b : Real, 1 < b →
      Tendsto (B b) l (nhds ((b^rho-1)/(b-1))))
    (hb : ∀ a b : Real, 0 < a → a < 1 → 1 < b →
      ∀ᶠ i in l, min (A a i) (B b i) ≤ g i ∧ g i ≤ max (A a i) (B b i)) :
    Tendsto g l (nhds rho) := by sorry
