-- Prove2me | Theorems.hex_b4.hex_87.Thm_regularlyVaryingTailSandwichWithNegligibleRemainderV1
-- name    : regularlyVaryingTailSandwichWithNegligibleRemainderV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:15:24.730642+00:00
-- url     : https://prove2.me/theorems/b487e093-bf3e-5ba5-8de3-b039f83890b0
-- title:
--   Regularly varying tail survives a negligible positive remainder
-- statement:
--   If a heavy tail is asymptotic to a regularly varying reference tail and a negligible remainder gives the usual sum-tail sandwich, the resulting tail is asymptotic to the same reference.
-- source:
--   Kyprianou Chapter 7, Lemma 7.15, marked regeneration

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem regularlyVaryingTailSandwichWithNegligibleRemainderV1
    (R A L H : Real → Real) (rho : Real)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity R rho)
    (hA : Tendsto (fun x : Real => A x / R x) atTop (nhds (1 : Real)))
    (hL : ∀ s : Real, 0 < s → s < 1 →
      Tendsto (fun x : Real => L ((1-s)*x) / R x) atTop (nhds (0 : Real)))
    (hLo : ∀ᶠ x : Real in atTop, A x ≤ H x)
    (hHi : ∀ s : Real, 0 < s → s < 1 →
      ∀ᶠ x : Real in atTop, H x ≤ A (s*x) + L ((1-s)*x)) :
    Tendsto (fun x : Real => H x / R x) atTop (nhds (1 : Real)) := by sorry
