-- Prove2me | Theorems.hex_59.hex_0b.Thm_Kyprianou_Ch05_monotoneDensityForwardFilter
-- name    : Kyprianou.Ch05.monotoneDensityForwardFilter
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:33:18.504811+00:00
-- url     : https://prove2.me/theorems/590bcf83-3cbb-4759-9233-2c4898553c47
-- title:
--   Monotone-density forward implication on an arbitrary positive scaling filter
-- statement:
--   Monotone-density forward implication on an arbitrary positive scaling filter
-- source:
--   Kyprianou (2006), Theorem 5.14 and Corollary 5.15.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.monotoneDensityForwardFilter
    (U : Measure Real) (u L : Real → Real) (rho : Real) (l : Filter Real)
    (he : ∀ᶠ x in l, 0 < x)
    (hL : ∀ x : Real, 0 < x → 0 < L x)
    (hr : 0 < rho)
    (hDensity : U = ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun x => ENNReal.ofReal (u x)))
    (hNonnegative : ∀ x : Real, 0 ≤ x → 0 ≤ u x)
    (hLocallyFinite : ∀ a : Real, U (Icc 0 a) < ⊤)
    (hScale : ∀ a : Real, 0 < a → Tendsto (fun x => a*x) l l)
    (hSlow : ∀ a : Real, 0 < a → Tendsto (fun x => L (a*x)/L x) l (nhds 1))
    (hMono : ∀ a b : Real, 0 < a → a < 1 → 1 < b →
      ∀ᶠ x in l, MonotoneOn u (Icc (a*x) (b*x)) ∨ AntitoneOn u (Icc (a*x) (b*x)))
    (hCum : Tendsto (fun x => (cumulativePotential U x).toReal /
      (x^rho * L x / Real.Gamma (1+rho))) l (nhds 1)) :
    Tendsto (fun x => u x / (x^(rho-1)*L x/Real.Gamma rho)) l (nhds 1) := by sorry
