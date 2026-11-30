-- Prove2me | Theorems.hex_ab.hex_16.Thm_CityLWE_agreement_test_advantage
-- name    : CityLWE.agreement_test_advantage
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T21:27:59.963133+00:00
-- url     : https://prove2.me/theorems/ab16f0b4-a7d5-59fe-ae68-bc6ff981860e
-- title:
--   Agreement test: a search solver gives decision advantage $\frac{N}{N-1}(p-\frac1N)^2-2^{-n}$
-- statement:
--   Let the prime modulus $q(n)$ be unary polynomial-time computable and polynomially bounded, and fix any family of error laws $\chi_n$ on $\mathbb Z_{q(n)}$. Let $m(n)$ be a unary polynomial-time sample count and let $S$ be a valid (uniform, polynomial-time) search adversary, with success probability $p_n$ of outputting the exact encoding of the secret on $m(n)$ LWE samples in dimension $n$. Write $N_n = q(n)^n$.
--
--   Then there are a unary polynomial-time sample count $m'(n)$ and a valid decision adversary $D$ such that for every $n$
--   $$\frac{N_n}{N_n-1}\Bigl(p_n-\frac1{N_n}\Bigr)^2-2^{-n}\;\le\;\mathrm{Adv}_n(D),$$
--   where $\mathrm{Adv}_n(D)$ is the decision advantage of $D$ between $m'(n)$ LWE samples and $m'(n)$ uniform samples (with $\frac{N}{N-1}$ read as $0$ when $N=1$).
--
--   This is the quantitative core of the reduction from decision LWE to search LWE: a search solver whose success beats the trivial guessing probability $1/N_n$ by a nonnegligible amount yields a distinguisher with nonnegligible advantage, using more samples sharing the same secret (the natural construction is a two-block masked agreement test with $m'=2m$). The hypotheses on $q$ match the mission's goal theorem; primality guarantees $N_n\ge 2^n$ for $n\ge1$.
-- source:
--   Oded Regev, On Lattices, Learning with Errors, Random Linear Codes, and Cryptography, JACM 56(6), 2009, Section 4 (search/decision equivalence). https://cims.nyu.edu/~regev/papers/qcrypto.pdf The bound is the quantitative core of the two-block masked agreement test described in the milestone "Secret recovery yields distinguishing advantage" of the mission Cryptology City I.

import Definitions.hex_aa.hex_3e.Def_CityLWE_DecisionExperiment
open QAlgorithms.Complexity PPSLattice

namespace CityLWE
theorem agreement_test_advantage (q : ℕ → ℕ)
    (hq_time : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (q n)))
    (hq_prime : ∀ n, (q n).Prime)
    (hq_poly : ∃ c k : ℕ, ∀ n, q n ≤ c * (n + 1) ^ k)
    (χ : (n : ℕ) → PMF (ZMod (q n)))
    (m : ℕ → ℕ) (hm : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (m n)))
    (S : RestrictedDec.Adversary) (hS : S.Valid) :
    ∃ m' : ℕ → ℕ, PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (m' n)) ∧
    ∃ D : RestrictedDec.Adversary, D.Valid ∧
      ∀ n, (q n : ℝ) ^ n / ((q n : ℝ) ^ n - 1) *
            (searchProb (q n) n (m n) n (χ n) S - 1 / (q n : ℝ) ^ n) ^ 2 - 1 / (2 : ℝ) ^ n ≤
          decisionAdvantage (q n) n (m' n) n (χ n) D := by sorry
end CityLWE
