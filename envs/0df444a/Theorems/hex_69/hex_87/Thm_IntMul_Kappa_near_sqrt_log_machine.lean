-- Prove2me | Theorems.hex_69.hex_87.Thm_IntMul_Kappa_near_sqrt_log_machine
-- name    : IntMul.Kappa.near_sqrt_log_machine
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-11-30T18:36:22.211937+00:00
-- url     : https://prove2.me/theorems/69879cdf-088e-518b-ab4d-1ec7b8ca607d
-- title:
--   A machine for exact multiplication at logarithmic exponent $10001/20000$
-- statement:
--   There is a single deterministic multitape Turing machine, with a fixed finite alphabet and tape count, that computes the exact product of every pair of $n$-bit integers for all $n\ge 1$, and whose worst-case running time satisfies
--   $$
--   T(n)\le C\,n\,(\lg n)^{10001/20000}\,(\log \lg n+1)^A
--   $$
--   for all sufficiently large $n$, where $\lg n=\max(\lceil\log_2 n\rceil,1)$, $C>0$, $A$ is a natural number, and $C,A$ and the threshold are independent of $n$.
--
--   The exponent $10001/20000=1/2+1/20000$ is the fixed excess above the square-root logarithmic exponent obtained from the November 24, 2026 OpenAI theorem with $\varepsilon=1/20000$. That theorem gives one machine for all input lengths and, for every fixed $\varepsilon>0$, a bound $O_\varepsilon(n(\log n)^{1/2+\varepsilon})$; the extra factor $(\log\lg n+1)^A$ only weakens the displayed bound. This is the machine-level input needed to derive the campaign saving $\kappa=0.4999$, whose target logarithmic exponent is $1-\kappa=5001/10000$.
--
--   **Formalization Note** The statement uses the platform's `MultitapeTM`, `MultipliesAt` and `lg` from `Definitions.Def_IntMul_MultitapeModel`. The time bound is required only from a threshold `n₀` on, while correctness is required at every positive length, matching `MulTimeBound`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes, November 24, 2026, commit 92b516ef8e2abf66c3db7aa31438d3010bc7956f, upper-bound theorem (one multiplier for all lengths), https://github.com/openai/math/tree/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026; fixed-excess specialization at epsilon = 1/20000 (candidate exponent 10001/20000), CrocSwap integer-mult-bounds PR #8102, https://github.com/CrocSwap/integer-mult-bounds/pull/8102

import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel

namespace IntMul.Kappa

theorem near_sqrt_log_machine :
    ∃ (M : MultitapeTM) (C : ℝ) (A n₀ : ℕ),
      0 < C ∧
      (∀ n : ℕ, 1 ≤ n → ∃ T : ℝ, MultipliesAt M n T) ∧
      (∀ n : ℕ, n₀ ≤ n →
        MultipliesAt M n
          (C * (n : ℝ) * (lg n : ℝ) ^ ((10001 / 20000 : ℝ)) *
            (Real.log (lg n) + 1) ^ A)) := by
  sorry

end IntMul.Kappa
