-- Prove2me | Theorems.hex_a6.hex_d0.Thm_IntMul_Kappa_scheduler_of_parameterized_machine
-- name    : IntMul.Kappa.scheduler_of_parameterized_machine
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-01T00:02:05.239156+00:00
-- url     : https://prove2.me/theorems/a6d0eda4-1b48-5d52-9719-2ad34cdc6bac
-- title:
--   Weighted universal scheduling of a parameterized multiplier (Section 6.3)
-- statement:
--   **Weighted universal scheduling of a parameterized multiplier.**
--
--   Let $U$ be a deterministic multitape Turing machine with a parameter tape $\tau$, distinct from the input and output tapes.  Assume:
--
--   1. $U$ is correct for every parameter word $p$: for every $p$ and every $n\ge 1$, the machine $U$ with parameter $p$ halts within some finite number of steps with the exact product of every pair of $n$-bit integers.
--   2. For every $j\ge 1$ there is a parameter word $p_j$ and a constant $C_j>0$ such that $U$ with parameter $p_j$ has worst-case time at most $C_j\,n\,(1+\log n)^{1/2+1/(j+2)}$ for all sufficiently large $n$.
--
--   Then there is a single unparameterized deterministic multitape machine $M$ that is correct at every positive length and, for every $j\ge 1$, has worst-case time
--   $$
--   C'_j\,n\,(1+\log n)^{1/2+1/(j+2)}
--   $$
--   for all sufficiently large $n$, with a constant $C'_j>0$ depending only on $j$.
--
--   The construction is the weighted universal search of Section 6.3: number the parameter words in computable diagonal order; in round $s$, restart the first $s$ attempts in turn and give attempt $i$ at most $2^{s-i}$ steps.  Round $s$ costs $O(2^s)$, and an attempt of index $i$ that takes $t$ steps finishes by round $i+\lceil\log_2(t+1)\rceil$ after total work $O(2^i(t+1))$.  Since every parameter run of $U$ is correct, the first completed attempt returns the exact product; the constant $C'_j$ is proportional to $2^{i_j}$, where $i_j$ is the index of the good parameter word $p_j$.
--
--   **Formalization Note** The conclusion is stated with the platform predicate `IntMul.MultipliesAt`, so the scheduler produces an ordinary unparameterized `IntMul.MultitapeTM`.
-- source:
--   OpenAI, *The logarithmic exponent of integer multiplication on tapes*, November 24, 2026, commit 92b516ef8e2abf66c3db7aa31438d3010bc7956f, Section 6.3 ('Scheduling within linear space'), p. 30: 'Use a weighted schedule as in universal search. Number the pairs (j, k) in computable diagonal order ... In round s = 1, 2, ..., restart the first s attempts in turn. Give index i at most 2^{s-i} actual steps and stop at the first completed output ... The whole of round s costs O(2^s) ... For a fixed successful attempt of index i taking t steps, round i + ceil(log2(t+1)) allows it to finish. The sum of all round costs up to that point is O(2^i (t+1)).'  Lean development: lean/OAI/Computability/NearSquareRoot/PhysicalKernelProfiles.lean (`uniform_of_profiles`) and FixedCandidateRowRelease.lean (`uniformMultiplicationSpec_of_row_guesses`).  https://github.com/openai/math/tree/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026

import Definitions.hex_9c.hex_e8.Def_IntMul_ParamMachine

namespace IntMul.Kappa

/-- The weighted universal search of Section 6.3 of the November 24, 2026
OpenAI preprint: one machine schedules all parameter words of a correct
parameterized multiplier.

Number the parameter words in computable diagonal order. In round `s`, restart
the first `s` attempts in turn and give attempt `i` at most `2^{s-i}` steps.
The whole round costs `O(2^s)`, and an attempt of index `i` that takes `t`
steps finishes by round `i + ⌈log₂(t+1)⌉`, after total work `O(2^i (t+1))`.
Since every parameter run of `U` is correct, the first completed attempt
returns the exact product. Applying this to a parameter word that realizes
`θ_j` gives a constant `C_j` for every `j`. -/
theorem scheduler_of_parameterized_machine
    (U : MultitapeTM) (paramTape : Fin U.k)
    (hparam : paramTape ≠ U.inTape ∧ paramTape ≠ U.outTape)
    (hcorrect : ∀ p : List Bool, ∀ n : ℕ, 1 ≤ n → ∃ T : ℝ,
      ParamMultipliesAt U paramTape p n T)
    (hbound : ∀ j : ℕ, 1 ≤ j → ∃ p : List Bool, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ParamMultipliesAt U paramTape p n
          (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^
            ((1 / 2 : ℝ) + 1 / (j + 2)))) :
    ∃ M : MultitapeTM,
      (∀ n : ℕ, 1 ≤ n → ∃ T : ℝ, MultipliesAt M n T) ∧
      (∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          MultipliesAt M n
            (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^
              ((1 / 2 : ℝ) + 1 / (j + 2)))) := by sorry

end IntMul.Kappa
