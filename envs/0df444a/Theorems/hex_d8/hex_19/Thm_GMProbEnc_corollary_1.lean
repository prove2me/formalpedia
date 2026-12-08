-- Prove2me | Theorems.hex_d8.hex_19.Thm_GMProbEnc_corollary_1
-- name    : GMProbEnc.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:32.694421+00:00
-- url     : https://prove2.me/theorems/d8194295-b52a-544c-ad43-9783d1e10241
-- title:
--   Corollary 1 — under the QRA, approximating Q_n on a polynomial fraction of H_k needs superpolynomial circuits
-- statement:
--   **Corollary 1** (pp. 294–295). Fix polynomials $P_1$ and $P_2$. Under the QRA, for all polynomials $Q$, for all sufficiently large $k$, every circuit $C[\cdot,\cdot]$ with two $2k$-bit inputs such that $C[n,\cdot]$ $(1/P_2(k))$-approximates $Q_n$ on $Z_n^1$ for (at least) a fraction $1/P_1(k)$ of the $n\in H_k$ has more than $Q(k)$ gates.
--
--   Differences from the source:
--   - reading: H_k = {n | n = p₁p₂, |p₁| = |p₂| = k} (pp. 278, 292) → p₁, p₂ odd, distinct primes of bit length k; reason: standing assumption of Section 6 (p. 291: 'In this section, p₁ and p₂ will be odd, distinct primes and n = p₁p₂'; Fact 4 needs it), and Section 3.1 refers to the Section 6 definitions (p. 278, 'Section 7' there); excluded: n = p² and n = 2p (only k = 2), where the Jacobi symbol and the residue counts of Fact 4 fail
--   - reading: QRA: 'Let P₁ be a fixed polynomial' (p. 292) → QRA quantifies over every polynomial P₁ (PosPoly); reason: Corollary 1's proof applies the QRA at an arbitrary P₁ (p. 295); the QRA is a hypothesis (a Prop), never an axiom
--   - reading: 'for a fraction 1/P(k)' of the elements of a set → at least a fraction: #{good} ≥ (1/P(k))·#set (#set ≤ P(k)·#good in ℕ for subsets); reason: the exact-fraction reading is equivalent for these lower bounds (a larger set only makes the circuit's task harder) and avoids non-integral cardinalities
--   - encoding: C_k the size of the minimum circuit → every circuit with the property has more than Q(k) gates; reason: a minimum over an empty set of circuits is +∞
--   - encoding: C[x, n] in the proof, C[n, x] in the QRA → C[n, x]: n first, then x, each in 2k bits; reason: the input order of a circuit does not change its size
--   - encoding: polynomials P with 1/P(k) → P : ℕ[X] with PosPoly P (P(k) ≥ 1 for every k); reason: 1/P(k) must be a positive real; every polynomial positive on ℕ is bounded above by one in ℕ[X] and the statements are monotone in P, so quantifying over ℕ[X] gives the same statements
--   - encoding: circuits with an unspecified gate basis, size = number of gates, inputs 'enough Boolean inputs' → Circuit n m over AND/OR (fan-in 2) and NOT, size = number of gates; structured inputs written as fixed-width big-endian bit strings (bitsBE) or in the published self-delimiting codes encStr/encNat, a circuit with n inputs reading the first n bits padded with 0; reason: the paper fixes no basis or input format; every statement is a superpolynomial size bound, invariant under a change of basis and under polynomial-size re-encodings of the input
-- source:
--   Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Corollary 1, pp. 294–295

import Mathlib
import Definitions.hex_f0.hex_2c.Def_GMProbEnc_QR

set_option autoImplicit false

open Polynomial

namespace GMProbEnc

open PPADSIS.SubexpSIS

/-- **Corollary 1** (Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), pp. 294–295). Fix
polynomials `P₁, P₂`. Under the QRA, for all polynomials `Q`, for all sufficiently large `k`, every
circuit `C[·,·]` (two `2k`-bit inputs) that `(1/P₂(k))`-approximates `Q_n` (as `C[n, ·]` on `Z_n^1`)
for (at least) a fraction `1/P₁(k)` of the `n ∈ H_k` has more than `Q(k)` gates. -/
theorem corollary_1 (hQRA : QRA) (P₁ P₂ : ℕ[X]) (hP₁ : PosPoly P₁) (hP₂ : PosPoly P₂)
    (Q : ℕ[X]) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ C : Circuit (2 * k + 2 * k) 1,
      AtLeastFraction (H k)
          (fun n => Approximates (Zone n) (Qn n) (fun x => C.bit (qrInput k n x)) (recip P₂ k))
          (recip P₁ k) →
        Q.eval k < C.size := by sorry

end GMProbEnc
