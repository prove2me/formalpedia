-- Prove2me | Theorems.hex_c2.hex_75.Thm_GMProbEnc_corollary_2
-- name    : GMProbEnc.corollary_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:32.949785+00:00
-- url     : https://prove2.me/theorems/c2753248-351e-51dd-83bf-963d0fb24661
-- title:
--   Corollary 2 — approximating Q_n with a revealed nonresidue is hard (corrected: under the QRA)
-- statement:
--   **Corollary 2** (p. 297), under the QRA. Let $P_1,P_2,P_3$ be polynomials. For each $k$ let $E_k\subseteq H_k$ contain (at least) a fraction $1/P_1(k)$ of the integers in $H_k$, and for each $n\in E_k$ let $S_n$ be (at least) a $1/P_2(k)$ fraction of the quadratic nonresidues in $Z_n^1$. Then for all polynomials $Q$, for all sufficiently large $k$, every circuit $C[\cdot,\cdot,\cdot]$ with three $2k$-bit inputs that, on inputs $n\in E_k$ and $s\in S_n$, $(1/P_3(k))$-approximates $Q_n$ (as $C[n,s,\cdot]$ on $Z_n^1$) has more than $Q(k)$ gates.
--
--   Differences from the source:
--   - correction: Corollary 2 printed without 'under the QRA' → the QRA is a hypothesis; reason: as for Theorem 2, of which it is a corollary: the remark right after it reads 'What this corollary says is that, assuming the QRA, …' (p. 297), and Section 3.1 derives the unapproximability of Q* from it 'under the Quadratic Residuosity Assumption' (p. 278)
--   - reading: H_k = {n | n = p₁p₂, |p₁| = |p₂| = k} (pp. 278, 292) → p₁, p₂ odd, distinct primes of bit length k; reason: standing assumption of Section 6 (p. 291: 'In this section, p₁ and p₂ will be odd, distinct primes and n = p₁p₂'; Fact 4 needs it), and Section 3.1 refers to the Section 6 definitions (p. 278, 'Section 7' there); excluded: n = p² and n = 2p (only k = 2), where the Jacobi symbol and the residue counts of Fact 4 fail
--   - reading: QRA: 'Let P₁ be a fixed polynomial' (p. 292) → QRA quantifies over every polynomial P₁ (PosPoly); reason: Corollary 1's proof applies the QRA at an arbitrary P₁ (p. 295); the QRA is a hypothesis (a Prop), never an axiom
--   - reading: 'for a fraction 1/P(k)' of the elements of a set → at least a fraction: #{good} ≥ (1/P(k))·#set (#set ≤ P(k)·#good in ℕ for subsets); reason: the exact-fraction reading is equivalent for these lower bounds (a larger set only makes the circuit's task harder) and avoids non-integral cardinalities
--   - encoding: polynomials P with 1/P(k) → P : ℕ[X] with PosPoly P (P(k) ≥ 1 for every k); reason: 1/P(k) must be a positive real; every polynomial positive on ℕ is bounded above by one in ℕ[X] and the statements are monotone in P, so quantifying over ℕ[X] gives the same statements
--   - encoding: c_k (a minimum circuit size) grows faster than any polynomial in k → for every polynomial R, for all sufficiently large k (in N'), every circuit with the property has more than R(k) gates; reason: the paper's own phrasing of the QRA (p. 292); a minimum over an empty set of circuits is +∞, never 0
--   - encoding: circuits with an unspecified gate basis, size = number of gates, inputs 'enough Boolean inputs' → Circuit n m over AND/OR (fan-in 2) and NOT, size = number of gates; structured inputs written as fixed-width big-endian bit strings (bitsBE) or in the published self-delimiting codes encStr/encNat, a circuit with n inputs reading the first n bits padded with 0; reason: the paper fixes no basis or input format; every statement is a superpolynomial size bound, invariant under a change of basis and under polynomial-size re-encodings of the input
-- source:
--   Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Corollary 2, p. 297

import Mathlib
import Definitions.hex_f0.hex_2c.Def_GMProbEnc_QR

set_option autoImplicit false

open Polynomial

namespace GMProbEnc

open PPADSIS.SubexpSIS

/-- **Corollary 2** (Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), p. 297), under the QRA.
Let `P₁, P₂, P₃` be polynomials. For each `k` let `E_k ⊆ H_k` contain (at least) a fraction `1/P₁(k)`
of the integers in `H_k`, and for each `n ∈ E_k` let `S_n` be (at least) a `1/P₂(k)` fraction of the
quadratic nonresidues in `Z_n^1`. Then for every polynomial `Q`, for all sufficiently large `k`, every
circuit `C[·,·,·]` (three `2k`-bit inputs) such that `C[n, s, ·]` `(1/P₃(k))`-approximates `Q_n` on
`Z_n^1` for all `n ∈ E_k` and `s ∈ S_n` has more than `Q(k)` gates. -/
theorem corollary_2 (hQRA : QRA) (P₁ P₂ P₃ : ℕ[X]) (hP₁ : PosPoly P₁) (hP₂ : PosPoly P₂)
    (hP₃ : PosPoly P₃)
    (E : ℕ → Finset ℕ) (hE : ∀ k, E k ⊆ H k) (hEfrac : ∀ k, (H k).card ≤ P₁.eval k * (E k).card)
    (S : ℕ → Finset ℕ) (hS : ∀ k, ∀ n ∈ E k, S n ⊆ NonRes n)
    (hSfrac : ∀ k, ∀ n ∈ E k, (NonRes n).card ≤ P₂.eval k * (S n).card) (Q : ℕ[X]) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ C : Circuit (2 * k + 2 * k + 2 * k) 1,
      (∀ n ∈ E k, ∀ s ∈ S n,
          Approximates (Zone n) (Qn n) (fun x => C.bit (qrInput3 k n s x)) (recip P₃ k)) →
        Q.eval k < C.size := by sorry

end GMProbEnc
