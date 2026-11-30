-- Prove2me | Theorems.hex_52.hex_b1.Thm_Kyprianou_Ch05_boundedCumulativeGlobalDoubling
-- name    : Kyprianou.Ch05.boundedCumulativeGlobalDoubling
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:44:51.386051+00:00
-- url     : https://prove2.me/theorems/52b13040-d3f5-5632-b434-1ca1ed5ef47f
-- title:
--   Global doubling for bounded cumulative functions
-- statement:
--   A bounded monotone cumulative function with a positive regular-variation ratio at zero satisfies a global doubling inequality.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open Filter Set
set_option autoImplicit false

theorem Kyprianou.Ch05.boundedCumulativeGlobalDoubling (F : Real → Real) (rho : Real) (hrho : 0 ≤ rho)
    (hm : Monotone F) (hn : ∀ x : Real, 0 ≤ F x)
    (hbounded : ∃ M : Real, ∀ x : Real, F x ≤ M)
    (hpos : ∀ᶠ x in nhdsWithin (0:Real) (Ioi 0), 0 < F x)
    (hDouble : Tendsto (fun x : Real => F (2*x)/F x)
      (nhdsWithin (0:Real) (Ioi 0)) (nhds ((2:Real)^rho))) :
    ∃ p : Real, 0 ≤ p ∧ ∀ x : Real, 0 < x → F (2*x) ≤ (2:Real)^p*F x := by sorry
