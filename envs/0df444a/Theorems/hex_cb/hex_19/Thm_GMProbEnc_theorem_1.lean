-- Prove2me | Theorems.hex_cb.hex_19.Thm_GMProbEnc_theorem_1
-- name    : GMProbEnc.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:25.81806+00:00
-- url     : https://prove2.me/theorems/cb19bfa0-9048-5c2b-9c46-a6046a6ac42d
-- title:
--   Theorem 1 — an oracle that approximates Q_n yields a probabilistic decision procedure for every x
-- statement:
--   **Theorem 1** (p. 293). Fix polynomials $P_1$ and $P_2$. There is a probabilistic polynomial-time algorithm $A$ with oracle access such that for every oracle $O[\cdot,\cdot]:\mathbb N\times\mathbb N\to\{0,1\}$, every hard integer $n$ ($n\in H_k$ for some $k$) for which $O[\cdot,n]$ $(1/P_1(|n|))$-approximates $Q_n$ on $Z_n^1$, and every $x\in Z_n^1$, $A^O$ on input $(n,x)$ correctly decides whether $x$ is a quadratic residue mod $n$ with probability (over its coins) greater than $1-1/P_2(|n|)$. The algorithm is fixed before the oracle.
--
--   Differences from the source:
--   - reading: H_k = {n | n = p₁p₂, |p₁| = |p₂| = k} (pp. 278, 292) → p₁, p₂ odd, distinct primes of bit length k; reason: standing assumption of Section 6 (p. 291: 'In this section, p₁ and p₂ will be odd, distinct primes and n = p₁p₂'; Fact 4 needs it), and Section 3.1 refers to the Section 6 definitions (p. 278, 'Section 7' there); excluded: n = p² and n = 2p (only k = 2), where the Jacobi symbol and the residue counts of Fact 4 fail
--   - encoding: 'a probabilistic poly(|n|) algorithm with oracle O' → OracleAlg: a polynomial-time computable next-action map on transcripts (input, coins, oracle answers), with polynomially many coins and oracle calls (IsPoly); reason: each oracle call costs one step; the total running time is polynomial in |n|
--   - encoding: input (n, x), output 'x is a quadratic residue' → input encNat n ++ encNat x, output the one-bit string [Q_n(x)]; reason: binary input encoding
--   - encoding: polynomials P with 1/P(k) → P : ℕ[X] with PosPoly P (P(k) ≥ 1 for every k); reason: 1/P(k) must be a positive real; every polynomial positive on ℕ is bounded above by one in ℕ[X] and the statements are monotone in P, so quantifying over ℕ[X] gives the same statements
-- source:
--   Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Theorem 1, p. 293

import Mathlib
import Definitions.hex_f0.hex_2c.Def_GMProbEnc_QR

set_option autoImplicit false

open Polynomial

namespace GMProbEnc

open PPADSIS.SubexpSIS

/-- **Theorem 1** (Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), p. 293). Fix polynomials
`P₁, P₂`. There is a probabilistic polynomial-time algorithm `A` with oracle access such that for every
oracle `O : ℕ × ℕ → {0,1}`, every hard integer `n` (`n ∈ H_k` for some `k`) for which `O[·, n]`
`(1/P₁(|n|))`-approximates `Q_n` on `Z_n^1`, and every `x ∈ Z_n^1`, `A^O` on input `(n, x)` outputs
`Q_n(x)` with probability (over its coins) greater than `1 − 1/P₂(|n|)`. The algorithm is fixed before
the oracle. -/
theorem theorem_1 (P₁ P₂ : ℕ[X]) (hP₁ : PosPoly P₁) (hP₂ : PosPoly P₂) :
    ∃ A : OracleAlg, A.IsPoly ∧
      ∀ (O : ℕ → ℕ → Bool) (k n : ℕ), n ∈ H k →
        Approximates (Zone n) (Qn n) (fun q => O q n) (recip P₁ (bitLen n)) →
          ∀ x ∈ Zone n,
            A.prob O (encNat n ++ encNat x) (fun out => out = [Qn n x]) > 1 - recip P₂ (bitLen n) := by sorry

end GMProbEnc
