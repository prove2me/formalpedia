-- Prove2me | Theorems.hex_cc.hex_4f.Thm_ConantFreitagMubayiTerry2026_incidences_le
-- name    : ConantFreitagMubayiTerry2026.incidences_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:33:08.917741+00:00
-- url     : https://prove2.me/theorems/cc4f99d9-62a0-5b86-99cf-d5397a6d78c5
-- title:
--   The incidence count t <= n(n-1)
-- statement:
--   A finite partial plane with n points whose lines all have at least two points has at most n(n-1) incidences.
-- source:
--   G. Conant, J. Freitag, D. Mubayi and C. Terry, A solution to the Erdős-Evans-Welsh problem, arXiv:2612.09330v1 (2026), Section 3, proof of Corollary cor:orderbound

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem incidences_le {P : Type} [Finite P] (L : Set (Set P)) (hL : IsPartialPlane L)
    (h2 : ∀ l ∈ L, ∃ p q, p ≠ q ∧ p ∈ l ∧ q ∈ l) :
    Nat.card (Incidences L) ≤ Nat.card P * (Nat.card P - 1) := by sorry

end ConantFreitagMubayiTerry2026
