-- Prove2me | Theorems.hex_ad.hex_1e.Thm_Kyprianou_Ch06_killedMeshRewardExponentRatio
-- name    : Kyprianou.Ch06.killedMeshRewardExponentRatio
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:17:48.095946+00:00
-- url     : https://prove2.me/theorems/ad1e9b25-e29e-5dc1-a3d2-98ce6bd4d87b
-- title:
--   Geometric killed mesh reward gives the discrete exponent ratio
-- statement:
--   For nested survival events and nonnegative measurable rewards with geometric marginal expectations and one-step survival factors, the total terminal-cell expected reward is the ratio of the two geometric decrements.
-- source:
--   Kyprianou (2006), Chapter 6; killed ladder mesh approximation.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem killedMeshRewardExponentRatio {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (S : Nat → Set Omega) (W : Nat → Omega → ENNReal)
    (hS : ∀ n, MeasurableSet (S n)) (hAnti : Antitone S)
    (hW : ∀ n, Measurable (W n))
    (p r : ENNReal) (hp : p ≤ 1) (hr : r < 1)
    (hMarginal : ∀ n, (∫⁻ w in S n, W n w ∂P) = r^n)
    (hNext : ∀ n, (∫⁻ w in S (n+1), W n w ∂P) = p*r^n) :
    (∫⁻ w, ∑' n : Nat, (S n \ S (n+1)).indicator (W n) w ∂P) =
      (1-p)/(1-r) := by
  sorry
end Kyprianou.Ch06
