-- Prove2me | Theorems.hex_5f.hex_57.Thm_GMProbEnc_remark_3_1
-- name    : GMProbEnc.remark_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:18.420586+00:00
-- url     : https://prove2.me/theorems/5f577c21-732f-5e3c-9528-2fb05b390be8
-- title:
--   Remark 3.1 — an unapproximable predicate is balanced on most indices
-- statement:
--   **Remark 3.1** (p. 278). Let $\mathbf B$ be an unapproximable predicate and $P_1,P_2$ polynomials. Then for all sufficiently large $k\in N'$, for (at least) a fraction $1-1/P_1(k)$ of the $i\in S_k$, both $|\Omega_i^0|/|\Omega_i|$ and $|\Omega_i^1|/|\Omega_i|$ are greater than $\tfrac12-1/P_2(k)$, written $|\Omega_i^v|>(\tfrac12-1/P_2(k))\,|\Omega_i|$ for $v=0,1$.
--
--   Differences from the source:
--   - encoding: |Ω_i^v|/|Ω_i| > 1/2 − 1/P₂(k) → |Ω_i^v| > (1/2 − 1/P₂(k))·|Ω_i|; reason: equal for |Ω_i| > 0; at |Ω_i| = 0 the ratio is undefined and the Lean form does not count i (such indices are few, since every circuit approximates B_i there)
--   - reading: 'for a fraction 1 − 1/P₁(k) of the i ∈ S_k' → at least that fraction; reason: the paper's remark is a lower bound on the number of balanced indices
--   - encoding: polynomials P with 1/P(k) → P : ℕ[X] with PosPoly P (P(k) ≥ 1 for every k); reason: 1/P(k) must be a positive real; every polynomial positive on ℕ is bounded above by one in ℕ[X] and the statements are monotone in P, so quantifying over ℕ[X] gives the same statements
--   - encoding: circuits with an unspecified gate basis, size = number of gates, inputs 'enough Boolean inputs' → Circuit n m over AND/OR (fan-in 2) and NOT, size = number of gates; structured inputs written as fixed-width big-endian bit strings (bitsBE) or in the published self-delimiting codes encStr/encNat, a circuit with n inputs reading the first n bits padded with 0; reason: the paper fixes no basis or input format; every statement is a superpolynomial size bound, invariant under a change of basis and under polynomial-size re-encodings of the input
--   - generalization: B a collection of predicates with the data of p. 277 (N' infinite, S_k a set of k-bit indices, Ω_i integers of at most k bits) that is unapproximable → any PredFamily satisfying clause (1) (IsUnapproximable), without the data requirements PredFamily.WF; reason: the argument (a constant circuit approximates B_i on every unbalanced index) never uses them, and every family with the p. 277 data is an instance
-- source:
--   Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Remark 3.1, p. 278

import Mathlib
import Definitions.hex_12.hex_2a.Def_GMProbEnc_UTP

set_option autoImplicit false

open Polynomial

namespace GMProbEnc

open PPADSIS.SubexpSIS

/-- **Remark 3.1** (Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), p. 278). If `B` is an
unapproximable predicate and `P₁, P₂` are polynomials, then for all sufficiently large `k ∈ N'`, for
(at least) a fraction `1 − 1/P₁(k)` of the `i ∈ S_k`, `|Ω_i^0|/|Ω_i|` and `|Ω_i^1|/|Ω_i|` are both
greater than `1/2 − 1/P₂(k)` (written `|Ω_i^v| > (1/2 − 1/P₂(k))·|Ω_i|`). -/
theorem remark_3_1 (F : PredFamily) (hF : F.IsUnapproximable) (P₁ P₂ : ℕ[X])
    (hP₁ : PosPoly P₁) (hP₂ : PosPoly P₂) :
    EventuallyIn F.idx fun k =>
      AtLeastFraction (F.S k)
        (fun i => ∀ v : Bool, ((F.Ωv i v).card : ℝ) > (1 / 2 - recip P₂ k) * ((F.Ω i).card : ℝ))
        (1 - recip P₁ k) := by sorry

end GMProbEnc
