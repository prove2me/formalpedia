-- Prove2me | Theorems.hex_7a.hex_24.Thm_GMProbEnc_lemma_1_s6
-- name    : GMProbEnc.lemma_1_s6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:34.968991+00:00
-- url     : https://prove2.me/theorems/7a24ecd3-5b75-5f7b-9a88-1a6de1a04306
-- title:
--   Lemma 1 (Section 6.1) — residuosity mod n is decidable in O(|n|³) time given the factorization
-- statement:
--   **Lemma 1** (Section 6.1, p. 291). Given the prime factorization of $n=p_1p_2$ ($p_1\neq p_2$ odd primes), deciding whether $q\in Z_n^*$ is a quadratic residue mod $n$ can be done in $O(|n|^3)$ time: there are a constant $c$ and one machine (Mathlib's multi-stack Turing machines `FinTM2`, through the published `TimeBoundedOn`) that on input $(n,p_1,p_2,q)$, each in binary, halts with output $Q_n(q)$ within $c\,|n|^3$ steps, for every such input.
--
--   Differences from the source:
--   - reading: 'a composite integer n' with its prime factorization → n = p₁p₂ with p₁, p₂ odd, distinct primes given with n; reason: standing assumption of Section 6 (p. 291: 'In this section, p₁ and p₂ will be odd, distinct primes and n = p₁p₂'), stated just before the lemma
--   - reading: 'O(|n|³) time' on the paper's Turing machines → a constant c with time ≤ c·|n|³ on every input, for one multi-stack Turing machine (Mathlib FinTM2), inputs in the published self-delimiting binary code; reason: the paper uses Turing machines (Section 4.1) without fixing tapes; a single-tape machine changes the exponent, so the multi-tape (multi-stack) model is declared
-- source:
--   Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Lemma 1 (Section 6.1), p. 291

import Mathlib
import Definitions.hex_f0.hex_2c.Def_GMProbEnc_QR

set_option autoImplicit false

open Polynomial

namespace GMProbEnc

open PPADSIS.SubexpSIS

/-- **Lemma 1** (Section 6.1) (Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), p. 291).
Given the prime factorization of `n = p₁p₂` (odd, distinct primes), deciding whether `q ∈ Z_n^*` is a
quadratic residue mod `n` can be done in `O(|n|³)` time: there are a constant `c` and one machine
(Mathlib's multi-stack Turing machines `FinTM2`, through the published `TimeBoundedOn`) that on
input `(n, p₁, p₂, q)` halts with output `Q_n(q)` within `c·|n|³` steps. -/
theorem lemma_1_s6 :
    ∃ c : ℕ, TimeBoundedOn FactoredInstance.code (fun a => [Qn (a.p₁ * a.p₂) a.q])
      (fun a => c * bitLen (a.p₁ * a.p₂) ^ 3) := by sorry

end GMProbEnc
