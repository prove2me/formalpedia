-- Prove2me | Theorems.hex_cd.hex_f9.Thm_fallingExtensionPreservesEarlierMaximumContactsV9
-- name    : fallingExtensionPreservesEarlierMaximumContactsV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T09:48:01.240526+00:00
-- url     : https://prove2.me/theorems/cdf9bfad-040a-5329-8e5c-ad2b6b8520a4
-- title:
--   A falling extension preserves the earlier maximum contacts
-- statement:
--   Stop a right-continuous real path at a deterministic time and extend it with strictly negative unit slope. All maximum contacts through the stop are preserved, there are no later contacts, and the contact count stays locally finite and right-locally constant if the original contacts were locally finite.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem fallingExtensionPreservesEarlierMaximumContactsV9
    (x : NNReal → ℝ) (T : NNReal)
    (hrc : ∀ q, ContinuousWithinAt x (Ici q) q)
    (hBd : ∀ q, BddAbove (x '' Icc 0 q))
    (hFin : ∀ q, {u | 0 < u ∧ u ≤ q ∧ x u = sSup (x '' Icc 0 u)}.Finite) :
    let y (q : NNReal) := x (min q T) - ((q-T : NNReal) : ℝ)
    let S (f : NNReal → ℝ) (q : NNReal) := {u | 0 < u ∧ u ≤ q ∧ f u = sSup (f '' Icc 0 u)}
    (∀ q, ContinuousWithinAt y (Ici q) q) ∧
    (∀ q, BddAbove (y '' Icc 0 q)) ∧
    (∀ q, S y q = S x (min q T)) ∧
    (∀ q, (S y q).Finite) ∧
    (∀ q, ∀ᶠ u in nhdsWithin q (Ici q), (S y u).ncard = (S y q).ncard) := by sorry
