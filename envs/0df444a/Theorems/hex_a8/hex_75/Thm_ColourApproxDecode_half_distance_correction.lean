-- Prove2me | Theorems.hex_a8.hex_75.Thm_ColourApproxDecode_half_distance_correction
-- name    : ColourApproxDecode.half_distance_correction
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:48.066724+00:00
-- url     : https://prove2.me/theorems/a8751d61-ca27-5477-bbc0-0bc856b0a915
-- title:
--   Error-correction consequence — the $(1+\varepsilon)$-approximate decoder corrects every error of weight at most $(1-\varepsilon/2)d/2$
-- statement:
--   Section 1, after Theorem 1 (p. 2): the algorithm $A_\varepsilon$ can correctly decide the logical effect of all errors of weight up to $(1-\varepsilon/2)d/2$, nearly the threshold $d/2$; the abstract states that for any $\varepsilon>0$ a polynomial-time algorithm corrects all errors of weight up to $(1-\varepsilon)d/2$ in the distance-$d$ colour code.
--
--   In Lean: for every $\varepsilon>0$ there are one logarithmic-cost RAM program and constants $c,p$ such that the program is an algorithm $A_\varepsilon$ of Theorem 1 (on every syndrome of the order-$k$ code it halts within $c(2k+2)^p$ with a $(1+\varepsilon)$-approximate decoding of the code) and, for every order $k$ ($d=2k+1$) and every X-error-set $E$ of the code with $|E|\le(1-\varepsilon/2)d/2$, run on the syndrome of $E$ it halts within $c(2k+2)^p$ with an error-set $E'$ of the code that has the same syndrome and is logically equivalent to $E$: the indicator of $E\oplus E'$ lies in the $\mathbb F_2$-span of the X-stabilizers (the stars of the checks). The abstract's $(1-\varepsilon)d/2$ form is the special case of a smaller weight bound.
--
--   Differences from the source:
--   - encoding: an algorithm whose run time is bounded by a polynomial in d → one program of the published logarithmic-cost RAM per ε, halting within logarithmic cost c·(d+1)^p with c, p depending on ε only; reason: polynomial time is robust under the choice of a reasonable machine; one program per ε uniform over all inputs is the paper's A_ε
--   - encoding: correctly decide the logical effect of the error → output E′ of the code with the same syndrome and E ⊕ E′ in the 𝔽₂-span of the X-stabilizer stars; reason: code capacity with X-errors only: logical equivalence is equality modulo X-stabilizers
--   - generalization: errors of weight less than (1 − ε/2)d/2 (proof, p. 2) → errors of weight at most (1 − ε/2)d/2; reason: (2+ε)(1 − ε/2)d/2 = (1 − ε²/4)d < d still holds; the page's strict form and the abstract's (1 − ε)d/2 are special cases
--   - reading: the algorithm A_ε (of Theorem 1) → a program that is shown, in the same statement, to have Theorem 1's properties (approximation and time) and to correct these errors; reason: the formal Theorem 1 is existential, so A_ε is not a named object; the conjunction pins the corrector to be a Theorem 1 algorithm
--   - generalization: the distance-d colour code (d ≥ 3 in the paper's pictures) → every order k ≥ 0 of the published triangular code, d = 2k+1, including k = 0 (one qubit, no checks); reason: the extra instance is trivial (only the empty syndrome); every distance-d triangular code of the paper is an instance
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Error-correction consequence (Section 1, after Theorem 1), p. 2

import Mathlib
import Definitions.hex_c3.hex_07.Def_ColourApproxDecode_Machine

set_option autoImplicit false

namespace ColourApproxDecode

open MinrankTW CountingLinExt33

/-- **Error-correction consequence** (arXiv:2606.18035v1, Section 1 after Theorem 1, p. 2; the
abstract, p. 1). For every `ε > 0` there are one program of the logarithmic-cost RAM and constants
`c, p` such that the program is an algorithm `A_ε` of Theorem 1 (on every syndrome of the order-`k`
code it halts within `c · (2k + 2)^p` with a `(1 + ε)`-approximate decoding in the code) and it
corrects every X-error-set `E` of the code of weight `|E| ≤ (1 - ε/2) d / 2`, `d = 2k + 1`: run on
the syndrome of `E` it halts within `c · (2k + 2)^p` with an error-set `E'` of the code having the
same syndrome and logically equivalent to `E` (the indicator of `E ⊕ E'` lies in the span of the
X-stabilizers). -/
theorem half_distance_correction :
    ∀ ε : ℝ, 0 < ε → ∃ (prog : List Instr) (c p : ℕ),
      (∀ (k : ℕ) (E₀ : Finset Tri), E₀ ⊆ qubits k →
        HaltsWithin prog (inputMem (encodeBounded k (boundedSyndrome k E₀)))
          (c * (2 * k + 2) ^ p)
          (fun mem => IsBoundedApprox k ε (boundedSyndrome k E₀) (decodeIndicator k mem))) ∧
      ∀ (k : ℕ) (E : Finset Tri), E ⊆ qubits k →
        2 * (E.card : ℝ) ≤ (1 - ε / 2) * (2 * k + 1) →
        HaltsWithin prog (inputMem (encodeBounded k (boundedSyndrome k E)))
          (c * (2 * k + 2) ^ p)
          (fun mem => decodeIndicator k mem ⊆ qubits k ∧
            boundedSyndrome k (decodeIndicator k mem) = boundedSyndrome k E ∧
            indicator (symmDiff E (decodeIndicator k mem)) ∈ xStabilizers k) := by sorry

end ColourApproxDecode
