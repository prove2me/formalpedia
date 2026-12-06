-- Prove2me | Theorems.hex_63.hex_1f.Thm_Kyprianou_Ch09_Games_lowPutAnalyticV1
-- name    : Kyprianou.Ch09.Games.lowPutAnalyticV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:24:34.84302+00:00
-- url     : https://prove2.me/theorems/631f1469-9373-50aa-88e6-29fe8948c9a7
-- title:
--   Scale candidate and obstacles for the low-penalty put game
-- statement:
--   The low-penalty scale candidate matches the exercise and cancellation obstacles at their boundaries, lies between them, and equals the penalty above the log strike.
-- source:
--   Kyprianou (2006), Theorem 9.14 and Baurdoux–Kyprianou (2008), §10.

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame

open MeasureTheory Set
open Kyprianou.Ch09.B1
set_option autoImplicit false

/-- The analytic low-penalty candidate is the raised floor of a shifted
ordinary put, with the correct boundaries and both exercise obstacles. -/

theorem Kyprianou.Ch09.Games.lowPutAnalyticV1 (K p r z δ : ℝ) (ψ W : ℝ → ℝ)
    (hK : 0 < K) (hp : 0 < p) (hr : 0 < r) (hδ : 0 ≤ δ)
    (hz : z < Real.log K) (hW : IsScale ψ 0 W)
    (hP : gamePenaltyAt K r z W = δ)
    (hA : Antitone (fun x => putGameCandidate K r z x W)) :
    let Kz := Real.exp z * r/p
    let U := fun x => putGameCandidate Kz r (gameLowerBarrier Kz p r) x W
    let V := fun x => putLowPenaltyValue K r z δ x W
    0 < Kz ∧ gameLowerBarrier Kz p r = z ∧
    (∀ x, putGameCandidate K r z x W = K-Kz+U x) ∧
    (∀ x, V x = max (K-Kz+U x) δ) ∧
    (∀ x, putGain K x ≤ V x ∧ V x ≤ putGain K x+δ) ∧
    (∀ x, x ≤ z → V x = putGain K x) ∧
    (∀ x, x ≤ Real.log K → V x = K-Kz+U x) ∧
    (∀ x, Real.log K ≤ x → V x = putGain K x+δ) := by sorry
