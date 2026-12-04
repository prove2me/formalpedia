-- Prove2me | Theorems.hex_cd.hex_fc.Thm_IntMul_Kappa_uniform_multiplier_sequence
-- name    : IntMul.Kappa.uniform_multiplier_sequence
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-11-30T23:14:54.336419+00:00
-- url     : https://prove2.me/theorems/cdfc8a52-fd5a-5352-9014-22821e7eb9b1
-- title:
--   One machine for all fixed logarithmic exponents $1/2+1/(j+2)$
-- statement:
--   **One machine for all fixed exponents $1/2+1/(j+2)$.**
--
--   Let a deterministic multitape Turing machine be as in the shared model `IntMul.MultitapeTM`: a fixed finite alphabet containing a blank, a start marker and the symbols $0,1,\#$, a fixed finite state set with distinct start and halting states, a fixed finite number $k\ge 2$ of one-way tapes, a read-only input tape, an output tape, and work tapes. On input $x\#y$ with $x,y\in\{0,1\}^n$, the machine must halt with the output tape holding exactly the $2n$-bit binary representation of $\operatorname{val}(x)\operatorname{val}(y)$, followed by blanks. The predicate $\operatorname{MultipliesAt}(M,n,T)$ means that this happens for every pair of $n$-bit inputs in at most $T$ steps.
--
--   The theorem asserts that there are one machine $M$ and, for every integer $j\ge1$, a constant $C_j>0$ such that
--
--   1. for every $n\ge1$ and every pair of $n$-bit strings $x,y$, the machine $M$ halts on input $x\#y$ with the exact product on its output tape; and
--   2. for every $j\ge1$, for all sufficiently large $n$ and every pair of $n$-bit inputs, the halting time is at most
--   $$C_j\,n\,(1+\log n)^{1/2+1/(j+2)},$$
--   where $\log$ is the natural logarithm.
--
--   The machine, its alphabet, its state set and its tape count are fixed independently of $j$ and of the input length. The constants $C_j$ may depend on $j$. The theorem is the intermediate "one machine for all exponents" statement used in Section 5 of the paper: the scheduled machine runs a weighted universal search over candidate programs for the fixed exponents $\theta_j=1/2+1/(j+2)$, and for every $j$ one fixed candidate succeeds within $O_j(n(1+\log n)^{\theta_j})$ steps. The paper then derives the single vanishing-excess form $n(1+\log n)^{1/2+o(1)}$ by letting $j$ grow with $n$. The paper's companion linear visited-space bound is not part of this statement, since the vanishing-excess corollary does not need it.
-- source:
--   OpenAI, *The logarithmic exponent of integer multiplication on tapes*, November 24, 2026, commit 92b516ef8e2abf66c3db7aa31438d3010bc7956f, Section 5 ('One machine for all exponents'), especially Section 5.3 ('Scheduling within linear space'), p. 20 and the paragraph 'For every j a fixed index has time O_j(n(1+log n)^{θ_j}) at sufficiently large n'; Lean development lean/OAI/Computability/NearSquareRoot/Main.lean, theorem `uniformMultiplication` / `uniformIntegerMultiplication` (specification `UniformWorstCaseSpec`). https://github.com/openai/math/tree/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026

import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel

import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel

namespace IntMul.Kappa

/-- One deterministic multitape machine multiplies every pair of `n`-bit
integers, and for every `j ≥ 1` its worst-case running time is eventually
`C_j n (1 + log n)^(1/2 + 1/(j+2))`.

This is the "one machine for all exponents" intermediate result of Section 5
of the November 24, 2026 OpenAI preprint *The logarithmic exponent of integer
multiplication on tapes*: the paper's Theorem 5.1 construction uses the fixed
exponents `θ_j = 1/2 + 1/(j+2)` and shows that one scheduled machine attains
all of them, with a constant depending on `j`. -/
theorem uniform_multiplier_sequence :
    ∃ M : MultitapeTM,
      (∀ n : ℕ, 1 ≤ n → ∃ T : ℝ, MultipliesAt M n T) ∧
      (∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          MultipliesAt M n
            (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^
              ((1 / 2 : ℝ) + 1 / (j + 2)))) := by
  sorry

end IntMul.Kappa
