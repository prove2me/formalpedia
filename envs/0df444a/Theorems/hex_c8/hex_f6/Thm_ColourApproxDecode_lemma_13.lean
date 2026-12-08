-- Prove2me | Theorems.hex_c8.hex_f6.Thm_ColourApproxDecode_lemma_13
-- name    : ColourApproxDecode.lemma_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:47.830072+00:00
-- url     : https://prove2.me/theorems/c8f67056-2e89-5d04-86ec-2c305ae871f5
-- title:
--   Lemma 13 — post-processing pushes a reduced-code error-set inside $T$ without gaining weight, in polynomial time (corrected: given $E$, not $|E|$)
-- statement:
--   Suppose that $S$ is a syndrome entirely contained in $T$ (a set of checks of the order-$k$ triangular code) and that $E$ is an error-set of the infinite lattice generating $S$ in the reduced lattice. Then there is an error-set $E'$ with all of its errors in $T$ (qubits of the code) that generates $S$ — in the bounded code, equivalently in the reduced code — and has $|E'|\le|E|$. Moreover, given $E$, such an $E'$ can be found in polynomial time: one logarithmic-cost RAM program, from $k$ and the list of faces of $E$, outputs such an $E'$ within $c(k+n+1)^p$, $n$ the binary length of the input.
--
--   Differences from the source:
--   - correction: Moreover, given |E|, the set E′ can be found in polynomial time → given E (the list of its faces), E′ is computed in polynomial time; reason: typo: the cardinality |E| cannot determine E′, and the post-processing of Section 6 (step 1b, p. 11) runs on the set E₂ itself
--   - reading: polynomial time → one logarithmic-cost RAM program halting within c·(k + n + 1)^p, n the binary length of the input (k, |E|, the faces); reason: the input is k and E; 'polynomial time' is read, as in Theorem 1 whose post-processing step this is (p. 11, step 1b), as polynomial in the code size d = 2k + 1 and the length of E's encoding, not in the binary length of k alone; polynomial time is robust under the choice of a reasonable machine
--   - generalization: the distance-d colour code (d ≥ 3 in the paper's pictures) → every order k ≥ 0 of the published triangular code, d = 2k+1, including k = 0 (one qubit, no checks); reason: the extra instance is trivial (only the empty syndrome); every distance-d triangular code of the paper is an instance
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Lemma 13, p. 12

import Mathlib
import Definitions.hex_c3.hex_07.Def_ColourApproxDecode_Machine

set_option autoImplicit false

namespace ColourApproxDecode

open MinrankTW CountingLinExt33

/-- **Lemma 13** (arXiv:2606.18035v1, pp. 12-13). Let `S` be a syndrome contained in `T` (a set of
checks of the order-`k` code) and `E` an error-set of the infinite lattice generating `S` in the
reduced lattice. Then there is an error-set `E'` with all its errors in `T` (qubits of the code)
generating `S` (in the bounded code, equivalently in the reduced code) with `|E'| ≤ |E|`.
Moreover, given `E`, such an `E'` can be found in polynomial time: one program of the
logarithmic-cost RAM does it within `c · (k + n + 1)^p`, `n` the logarithmic length of the input. -/
theorem lemma_13 :
    (∀ (k : ℕ) (E : Finset Tri), reducedSyndrome k E ⊆ checks k →
      ∃ E' : Finset Tri, E' ⊆ qubits k ∧ boundedSyndrome k E' = reducedSyndrome k E ∧
        reducedSyndrome k E' = reducedSyndrome k E ∧ E'.card ≤ E.card) ∧
    ∃ (prog : List Instr) (c p : ℕ),
      ∀ (k : ℕ) (l : List Tri), l.Nodup → reducedSyndrome k l.toFinset ⊆ checks k →
        HaltsWithin prog (inputMem (encodeKTris k l))
          (c * (k + inputSize (encodeKTris k l) + 1) ^ p)
          (fun mem => decodeTriList mem ⊆ qubits k ∧
            boundedSyndrome k (decodeTriList mem) = reducedSyndrome k l.toFinset ∧
            reducedSyndrome k (decodeTriList mem) = reducedSyndrome k l.toFinset ∧
            (decodeTriList mem).card ≤ l.length) := by sorry

end ColourApproxDecode
