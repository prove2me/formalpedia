-- Prove2me | Theorems.hex_86.hex_1b.Thm_Kyprianou_Ch05_monotoneDensityNormalisedSecants
-- name    : Kyprianou.Ch05.monotoneDensityNormalisedSecants
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:35:53.138962+00:00
-- url     : https://prove2.me/theorems/861b0e3b-c389-5fd8-99fa-be9b5a3dcf8e
-- title:
--   Normalised cumulative secant limits
-- statement:
--   Normalised cumulative secant limits
-- source:
--   Kyprianou (2006), Theorem 5.14.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.monotoneDensityNormalisedSecants
    (F L : Real → Real) (rho : Real) (l : Filter Real)
    (he : ∀ᶠ x in l, 0 < x)
    (hL : ∀ x : Real, 0 < x → 0 < L x)
    (hr : 0 < rho)
    (hScale : ∀ a : Real, 0 < a → Tendsto (fun x => a*x) l l)
    (hSlow : ∀ a : Real, 0 < a → Tendsto (fun x => L (a*x)/L x) l (nhds 1))
    (hCum : Tendsto (fun x => F x / (x^rho * L x / Real.Gamma (1+rho))) l (nhds 1)) :
    (∀ a : Real, 0 < a → a < 1 → Tendsto
      (fun x => (F x/(x^rho*L x/Real.Gamma (1+rho)) -
        F (a*x)/(x^rho*L x/Real.Gamma (1+rho)))/(1-a)) l
      (nhds ((1-a^rho)/(1-a)))) ∧
    (∀ b : Real, 1 < b → Tendsto
      (fun x => (F (b*x)/(x^rho*L x/Real.Gamma (1+rho)) -
        F x/(x^rho*L x/Real.Gamma (1+rho)))/(b-1)) l
      (nhds ((b^rho-1)/(b-1)))) := by sorry
