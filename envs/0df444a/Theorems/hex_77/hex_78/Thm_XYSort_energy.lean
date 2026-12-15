-- Prove2me | Theorems.hex_77.hex_78.Thm_XYSort_energy
-- name    : XYSort.energy
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T19:40:33.03051+00:00
-- url     : https://prove2.me/theorems/7778f276-1329-5443-872a-f7087aa4a272
-- title:
--   Appendix A.1–A.2 — Residual identities and weight growth
-- statement:
--   The normal equations imply (6) and (7). With a bounded feasible witness and downward rounding, one update increases the weighted witness sum by at most $\eta R^2$.
-- source:
--   https://zamir.prof/pub/xysort.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem XYSort.energy {m q : ℕ} (F : Fin m → Fin q → ℝ)
    (w : Fin m → ℝ) (z : Fin q → ℝ) (r : Fin m → ℝ)
    (hr : ∀ i, r i = 1 - w i * ∑ j, F i j * z j)
    (hn : ∀ j, z j + (∑ i, F i j * w i ^ 2 * (∑ k, F i k * z k)) = ∑ i, F i j * w i) :
    (∀ j, (∑ i, F i j * w i * r i) = z j) ∧
    (∑ i, r i ^ 2) + (∑ j, z j ^ 2) ≤ m ∧
    (∑ i, r i) = (∑ i, r i ^ 2) + (∑ j, z j ^ 2) ∧
    ∀ (u : Fin q → ℝ) (x b : Fin m → ℝ) (η R : ℝ),
      (∀ i, x i = ∑ j, F i j * u j) → (∀ i, 1 ≤ x i) →
      (∀ i, 0 ≤ w i) → (∀ i, b i ≤ r i) → 0 ≤ η →
      (∀ j, |u j| ≤ R) → (m : ℝ) * q ≤ R ^ 2 →
      (∑ i, w i * (1 + η * b i) * x i) ≤ (∑ i, w i * x i) + η * R ^ 2 := by sorry
