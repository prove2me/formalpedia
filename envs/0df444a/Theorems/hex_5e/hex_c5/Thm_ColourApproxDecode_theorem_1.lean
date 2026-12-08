-- Prove2me | Theorems.hex_5e.hex_c5.Thm_ColourApproxDecode_theorem_1
-- name    : ColourApproxDecode.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:47.936211+00:00
-- url     : https://prove2.me/theorems/5ec594bf-21de-5687-8137-fd12b530e167
-- title:
--   Theorem 1 — a polynomial-time $(1+\varepsilon)$-approximate decoder for the distance-$d$ triangular colour code
-- statement:
--   For every $\varepsilon>0$ there is an algorithm $A_\varepsilon$ such that, given any syndrome $S$ of the distance-$d$ code-capacity (X-error) triangular 6.6.6 colour code,
--
--   * $A_\varepsilon$ outputs an error-set $E$ of the code generating $S$ with $|E|\le(1+\varepsilon)\,\mathrm{OPT}$, where $\mathrm{OPT}$ is the size of a minimal error-set of the code generating $S$;
--   * the running time of $A_\varepsilon$ is bounded by a polynomial in $d$.
--
--   In Lean: for every $\varepsilon>0$ there are one logarithmic-cost RAM program and constants $c,p$ such that for every order $k$ ($d=2k+1$) and every error-set $E_0$ of the code, the program run on $k$ and the syndrome bits of $E_0$ halts within logarithmic cost $c(2k+2)^p$ with the indicator of an error-set $E$ of the code that has the same syndrome and satisfies $|E|\le(1+\varepsilon)|E_1|$ for every error-set $E_1$ of the code with that syndrome.
--
--   Differences from the source:
--   - encoding: an algorithm whose run time is bounded by a polynomial in d → one program of the published logarithmic-cost RAM per ε, halting within logarithmic cost c·(d+1)^p with c, p depending on ε only; reason: polynomial time is robust under the choice of a reasonable machine; one program per ε uniform over all inputs is the paper's A_ε
--   - encoding: any syndrome S in the distance d colour code → the syndrome (on the published checks, in their order) of some error-set E₀ of the order-k code; output the indicator over the published qubits; reason: a syndrome is the check outcome of an error; for this code every bit pattern is one (full-rank checks; verified by exact solving for k = 1, 2), so no pattern is excluded
--   - encoding: |E| ≤ (1+ε)OPT, OPT the size of a minimal error-set generating S → |E| ≤ (1+ε)|E₀| for every error-set E₀ generating S; reason: the minimum of a nonempty set of natural numbers is attained, so the two are equivalent
--   - generalization: the distance-d colour code (d ≥ 3 in the paper's pictures) → every order k ≥ 0 of the published triangular code, d = 2k+1, including k = 0 (one qubit, no checks); reason: the extra instance is trivial (only the empty syndrome); every distance-d triangular code of the paper is an instance
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Theorem 1, p. 1

import Mathlib
import Definitions.hex_c3.hex_07.Def_ColourApproxDecode_Machine

set_option autoImplicit false

namespace ColourApproxDecode

open QECDecodingHardness.AllThree MinrankTW CountingLinExt33

/-- **Theorem 1** (arXiv:2606.18035v1, pp. 1-2). For every `ε > 0` there is one program `A_ε` of
the logarithmic-cost RAM and constants `c, p` such that, for every order `k` (distance
`d = 2k + 1`) of the triangular colour code and every syndrome `σ` of that code (the syndrome of
some error-set `E₀` of the code), `A_ε` run on `k` and the syndrome bits halts within logarithmic
cost `c · (d + 1)^p` and outputs an error-set of the code generating `σ` with weight at most
`(1 + ε)` times the weight of every error-set of the code generating `σ`. -/
theorem theorem_1 :
    ∀ ε : ℝ, 0 < ε → ∃ (prog : List Instr) (c p : ℕ),
      ∀ (k : ℕ) (E₀ : Finset Tri), E₀ ⊆ qubits k →
        HaltsWithin prog (inputMem (encodeBounded k (boundedSyndrome k E₀)))
          (c * (2 * k + 2) ^ p)
          (fun mem => IsBoundedApprox k ε (boundedSyndrome k E₀) (decodeIndicator k mem)) := by sorry

end ColourApproxDecode
