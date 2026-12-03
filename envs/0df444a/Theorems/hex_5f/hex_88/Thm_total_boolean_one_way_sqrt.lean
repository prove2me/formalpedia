-- Prove2me | Theorems.hex_5f.hex_88.Thm_total_boolean_one_way_sqrt
-- name    : total_boolean_one_way_sqrt
-- status  : Proved
-- author  : @Abhishek Anand
-- created : 2026-12-03T02:11:34.997457+00:00
-- url     : https://prove2.me/theorems/5f887fa1-0359-532a-9539-a090034e36f8
-- title:
--   Exponential quantum advantage in one-way communication for a total Boolean function
-- statement:
--   For every sufficiently large $n$, there is a total Boolean function on $n$ bits per party with a one-way quantum protocol using $O(\log n)$ qubits and no shared entanglement. Every public-coin classical one-way protocol for the same function requires $\Omega(\sqrt{n/\log n})$ bits. Both bounds allow error at most $1/3$ on every input.
-- source:
--   Abhishek Anand (2026), Theorem 1, p. 1. https://hexagonmath.org/pdf/2612.00252v1#page=1

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log

open Finset

theorem total_boolean_one_way_sqrt :
    ∃ B n₀ : ℕ, 0 < B ∧ ∀ n ≥ n₀,
    ∃ (f : Fin (2^n) → Fin (2^n) → Bool) (q : ℕ),
      q ≤ 2 + 12 * Nat.clog 2 n ∧
      (∃ (K : Type) (_ : Fintype K), Fintype.card K = 2^q ∧
        ∃ (send : Fin (2^n) → K → ℝ)
          (gate : Fin (2^n) → (K → ℝ) → (K → ℝ))
          (accept : Fin (2^n) → K → Bool),
          (∀ x, ∑ i, send x i ^ 2 = 1) ∧
          (∀ y (r s : ℝ) u v, gate y (fun i => r*u i+s*v i) =
             fun i => r*gate y u i + s*gate y v i) ∧
          (∀ y u, ∑ i, gate y u i ^ 2 = ∑ i, u i ^ 2) ∧
          ∀ x y, |(∑ i, if accept y i then gate y (send x) i ^ 2 else 0) -
            (if f x y then 1 else 0)| ≤ (1:ℝ)/3) ∧
      (∀ (c : ℕ) (Ω : Type) (_ : Fintype Ω)
        (p : Ω → ℝ) (enc : Ω → Fin (2^n) → Fin (2^c))
        (dec : Ω → Fin (2^c) → Fin (2^n) → Bool),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        (∀ x y, |(∑ i, p i * (if dec i (enc i x) y then 1 else 0)) -
          (if f x y then 1 else 0)| ≤ (1:ℝ)/3) →
        n ≤ B*c^2*Nat.clog 2 n) := by sorry
