-- Prove2me | Theorems.hex_73.hex_ea.Thm_ElliottHalberstam_sum_Ico_period
-- name    : ElliottHalberstam.sum_Ico_period
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:37:21.8088+00:00
-- url     : https://prove2.me/theorems/73ea165a-5d96-50fc-b1df-79887e8650f1
-- title:
--   A sum over q consecutive integers is a sum over ℤ/qℤ
-- statement:
--   For $f : \mathbb{Z}/q\mathbb{Z} \to \mathbb{C}$ and $N \in \mathbb{N}$,
--   $$\sum_{n=N}^{N+q-1} f(n \bmod q) = \sum_{j \in \mathbb{Z}/q} f(j).$$
--
--   _Role:_ periodicity used to bound character sums over intervals.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/CharacterSums.lean#L28-L38

import Mathlib

open Finset
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.sum_Ico_period (f : ZMod q → ℂ) (N : ℕ) :
    ∑ n ∈ Ico N (N + q), f (n : ZMod q) = ∑ j : ZMod q, f j := by sorry
