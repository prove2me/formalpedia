-- Prove2me | Theorems.hex_89.hex_80.Thm_Young_Hybrid_sum_pairs_eq_sum_sum
-- name    : Young.Hybrid.sum_pairs_eq_sum_sum
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:08.081148+00:00
-- url     : https://prove2.me/theorems/89802ed8-a4fd-530f-b8a8-f458a47d8e1b
-- title:
--   Reorganising a sum over pairs
-- statement:
--   Reorganising a sum over pairs $(a, b)$ with $b \le  B$ and $a \le  L(b)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Trivial`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Trivial.lean#L82-L103

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

theorem Young.Hybrid.sum_pairs_eq_sum_sum {β : Type*} [AddCommMonoid β] (P : Finset (ℕ × ℕ)) (B : ℕ)
    (L : ℕ → ℕ) (hP : ∀ p ∈ P, (1 ≤ p.1 ∧ p.1 ≤ L p.2) ∧ (1 ≤ p.2 ∧ p.2 ≤ B))
    (f : ℕ × ℕ → β) :
    ∑ p ∈ P, f p = ∑ b ∈ Icc 1 B, ∑ a ∈ Icc 1 (L b), if (a, b) ∈ P then f (a, b) else 0 := by sorry
