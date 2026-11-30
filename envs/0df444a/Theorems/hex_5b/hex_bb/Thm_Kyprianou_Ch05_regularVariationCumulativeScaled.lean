-- Prove2me | Theorems.hex_5b.hex_bb.Thm_Kyprianou_Ch05_regularVariationCumulativeScaled
-- name    : Kyprianou.Ch05.regularVariationCumulativeScaled
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:27:24.665038+00:00
-- url     : https://prove2.me/theorems/5bbbd212-c160-4c72-b6fe-3c037c85a2ef
-- title:
--   Normalised cumulative limits at a fixed positive rescaling
-- statement:
--   Normalised cumulative limits at a fixed positive rescaling
-- source:
--   Kyprianou (2006), Theorem 5.14, secant proof.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.regularVariationCumulativeScaled
    (F L : Real → Real) (rho : Real) (l : Filter Real)
    (he : ∀ᶠ x in l, 0 < x)
    (hL : ∀ x : Real, 0 < x → 0 < L x)
    (hCum : Tendsto (fun x => F x / (x^rho * L x / Real.Gamma (1+rho))) l (nhds 1))
    (hr : 0 < rho) (a : Real) (ha : 0 < a)
    (hScale : Tendsto (fun x => a*x) l l)
    (hSlow : Tendsto (fun x => L (a*x)/L x) l (nhds 1)) :
    Tendsto (fun x => F (a*x)/(x^rho * L x / Real.Gamma (1+rho))) l (nhds (a^rho)) := by sorry
