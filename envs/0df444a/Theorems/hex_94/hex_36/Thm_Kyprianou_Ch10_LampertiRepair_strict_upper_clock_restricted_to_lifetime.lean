-- Prove2me | Theorems.hex_94.hex_36.Thm_Kyprianou_Ch10_LampertiRepair_strict_upper_clock_restricted_to_lifetime
-- name    : Kyprianou.Ch10.LampertiRepair.strict_upper_clock_restricted_to_lifetime
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:52:09.194784+00:00
-- url     : https://prove2.me/theorems/94369ed8-5626-5268-b07b-0c9f3f429a91
-- title:
--   Strict upper exit before the lower lifetime survives restriction to the live path
-- statement:
--   The live upper infimum is the same when strictly before the lifetime; otherwise it is infinite. The lower comparison agrees when there is no finite tie.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.strict_upper_clock_restricted_to_lifetime (S : Set ℝ≥0∞) (L : ℝ≥0∞) :
    (sInf (S ∩ Iio L) = if sInf S < L then sInf S else ⊤) ∧
    (sInf (S ∩ Iio L) < L ↔ sInf S < L) ∧
    (sInf S ≠ L ∨ L = ⊤ → (L < sInf (S ∩ Iio L) ↔ L < sInf S)) := by sorry
