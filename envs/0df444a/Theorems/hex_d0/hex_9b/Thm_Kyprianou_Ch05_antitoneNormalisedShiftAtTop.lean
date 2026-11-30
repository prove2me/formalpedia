-- Prove2me | Theorems.hex_d0.hex_9b.Thm_Kyprianou_Ch05_antitoneNormalisedShiftAtTop
-- name    : Kyprianou.Ch05.antitoneNormalisedShiftAtTop
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:25:48.429054+00:00
-- url     : https://prove2.me/theorems/d09b8bda-23e1-5d33-8e8e-3abf47034a9d
-- title:
--   Additive shift preserves a normalised antitone limit
-- statement:
--   A fixed additive shift preserves a normalised limit when the numerator is eventually antitone and its fixed multiplicative scales converge to the corresponding powers.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open Filter Set
set_option autoImplicit false

theorem Kyprianou.Ch05.antitoneNormalisedShiftAtTop (f D : Real → Real) (p a c : Real)
    (hm : AntitoneOn f (Ici a))
    (hD : ∀ᶠ x in atTop, 0 < D x)
    (hscale : ∀ k : Real, 0 < k →
      Tendsto (fun x => f (k*x)/D x) atTop (nhds (k^p))) :
    Tendsto (fun x => f (x+c)/D x) atTop (nhds 1) := by sorry
