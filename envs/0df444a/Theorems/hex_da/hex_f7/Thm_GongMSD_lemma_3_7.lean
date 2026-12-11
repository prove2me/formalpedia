-- Prove2me | Theorems.hex_da.hex_f7.Thm_GongMSD_lemma_3_7
-- name    : GongMSD.lemma_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:17.733403+00:00
-- url     : https://prove2.me/theorems/daf7ef34-c343-59f7-b6f9-439a1133f2c0
-- title:
--   Lemma 3.7 — multinomial coefficient parity (Lucas): odd iff no carrying; even if more than $\mathrm{wt}(n)$ positive parts
-- statement:
--   For every $m$ and $e_1,\dots,e_m\in\mathbb N$ with $n=\sum e_i$, the multinomial coefficient $\binom{n}{e_1,\dots,e_m}$ is odd iff in every bit position at most one of the $e_i$ has a $1$ (no carrying). If moreover all $e_i$ are positive and $m>\mathrm{wt}(n)$, the coefficient is even.
--
--   Differences from the source:
--   - generalization: $e_i$ positive integers → $e_i\in\mathbb N$ (zero parts allowed) in the equivalence; reason: zero parts change neither the coefficient nor the carries; the corollary keeps positivity, where it is needed
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Lemma 3.7, p. 19

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Lemma 3.7** (corollary of Lucas' theorem; arXiv:2608.09727v1, p. 19). The multinomial
coefficient `(n; e_1, …, e_m)`, `n = Σ e_i`, is odd iff no bit position carries a `1` in two different
`e_i` (no carrying); if all `e_i` are positive and `m > wt(n)`, it is even. -/
theorem lemma_3_7 {m : ℕ} (e : Fin m → ℕ) :
    (Odd (Nat.multinomial Finset.univ e) ↔
        ∀ i j : Fin m, i ≠ j → ∀ t : ℕ, ¬ (Nat.testBit (e i) t = true ∧ Nat.testBit (e j) t = true)) ∧
      ((∀ i, 0 < e i) → binWt (∑ i, e i) < m → Even (Nat.multinomial Finset.univ e)) := by sorry

end GongMSD
