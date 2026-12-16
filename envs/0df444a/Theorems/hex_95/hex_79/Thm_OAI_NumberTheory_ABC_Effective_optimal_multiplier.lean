-- Prove2me | Theorems.hex_95.hex_79.Thm_OAI_NumberTheory_ABC_Effective_optimal_multiplier
-- name    : OAI.NumberTheory.ABC.Effective.optimal_multiplier
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T15:02:33.591677+00:00
-- url     : https://prove2.me/theorems/9579a4f5-b5d0-59b9-81eb-4c05c3ee7ea7
-- title:
--   §13.2 (the least multiplier) — the least valid K_ε is attained by a triple below the cutoff
-- statement:
--   OpenAI, p. 60: “Thus the maximum is attained with $2 \le c \le B_\varepsilon$. For each such $c$ take every $1 \le a < c$ with $\gcd(a, c) = 1$ and put $b = c - a$. This includes all primitive positive sums in the range. …” and, of the finite search for rational $\varepsilon = u/v$: “The positive $v$th root of their maximum is the least $K_\varepsilon$.”
--
--   The statement: for every real $\delta > 0$, with the bundle's `cut δ` (admissible triples with $c <$ `cutoff δ`), `optimum δ` (the supremum of the ratios $c/\mathrm{rad}(abc)^{1+\delta}$ over `cut δ`) and `multipliers δ` (the real $C$ with $c \le C\,\mathrm{rad}(abc)^{1+\delta}$ for every admissible triple): the set `cut δ` is finite, `optimum δ` $> 0$, `optimum δ` is the least element of `multipliers δ`, and it is the greatest element of the set of ratios over `cut δ`. It is OpenAI's comparator statement `optimal_multiplier`, unchanged apart from its docstring.
--
--   *Formalization note.* The statement says nothing about computability, which the paper also asserts (p. 1: “For rational $\varepsilon > 0$ the least possible $K_\varepsilon$ is computable”); the statements [`primrec_maximizers`](https://prove2.me/theorems/74ec41ef-dc40-5698-9363-a7392ef1f390) and [`primrec_optimum`](https://prove2.me/theorems/a838ad76-81ce-5377-972a-2d7429cca30e) carry that. It is for every positive real increment, where the paper's finite search is for rational ones, and its search range is the Lean's `cutoff δ`, not $B_\varepsilon$. The paper's “maximum” and “least $K_\varepsilon$” are the Lean's `optimum δ` as a supremum.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf, p. 60, §13.2 (the least multiplier); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveABC.lean (result family 383), Apache License 2.0

import Definitions.hex_3d.hex_0e.Def_ABCEffective

namespace OAI.NumberTheory.ABC.Effective

theorem optimal_multiplier (δ : ℝ) (hδ : 0 < δ) :
    (cut δ).Finite ∧ 0 < optimum δ ∧ IsLeast (multipliers δ) (optimum δ) ∧
      IsGreatest (ratio δ '' cut δ) (optimum δ) := by
  sorry

end OAI.NumberTheory.ABC.Effective
