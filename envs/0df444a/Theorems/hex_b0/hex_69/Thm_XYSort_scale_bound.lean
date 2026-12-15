-- Prove2me | Theorems.hex_b0.hex_69.Thm_XYSort_scale_bound
-- name    : XYSort.scale_bound
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T19:40:02.817997+00:00
-- url     : https://prove2.me/theorems/b069bf48-e271-5a01-a7b0-499f641a87ca
-- title:
--   Claim 6.1 — Distinct scales at each vertex
-- statement:
--   An integer labeling with distinct adjacent values and distinct incident dyadic scales allows at most $4M\lceil\log_2 M\rceil$ directed edges on $M$ vertices, counting both orientations. The empty graph is included.
-- source:
--   https://zamir.prof/pub/xysort.pdf

import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card

theorem XYSort.scale_bound {V : Type} [Fintype V] (a : V → ℤ) (E : Finset (V × V))
    (hsym : ∀ x y, (x,y) ∈ E → (y,x) ∈ E)
    (hne : ∀ x y, (x,y) ∈ E → a x ≠ a y)
    (huniq : ∀ x y z, (x,y) ∈ E → (x,z) ∈ E →
      Nat.log 2 (a x - a y).natAbs = Nat.log 2 (a x - a z).natAbs → y = z) :
    E.card ≤ 4 * Fintype.card V * Nat.clog 2 (Fintype.card V) := by sorry
