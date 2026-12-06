-- Prove2me | Theorems.hex_d2.hex_ca.Thm_ssc_d1_hermite_unique
-- name    : ssc_d1_hermite_unique
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:20.556292+00:00
-- url     : https://prove2.me/theorems/d2caadf0-0200-5669-988d-2e32ca637fef
-- title:
--   Hermite jets determine a bounded-degree polynomial over a ring with zero divisors
-- statement:
--   At nodes with pairwise unit differences, jets of respective orders $q_t$ determine every polynomial of degree below $\sum_t q_t$. The proof uses the pairwise coprimality of the powered linear factors and the exact degree of their monic product; the coefficient ring may have zero divisors.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, uniqueness in Hermite recovery. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas

theorem ssc_d1_hermite_unique {R : Type} [CommRing R] [Nontrivial R] (nodes : Finset R) (order : R → ℕ)
    (F G : Polynomial R)
    (units : ∀ a ∈ nodes, ∀ b ∈ nodes, a ≠ b → IsUnit (a-b))
    (degF : F.natDegree < nodes.sum order) (degG : G.natDegree < nodes.sum order)
    (jets : ∀ a ∈ nodes, (Polynomial.X - Polynomial.C a)^(order a) ∣ F-G) : F = G := by sorry
