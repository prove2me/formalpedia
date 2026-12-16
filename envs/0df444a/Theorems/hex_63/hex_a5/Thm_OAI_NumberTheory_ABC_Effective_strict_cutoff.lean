-- Prove2me | Theorems.hex_63.hex_a5.Thm_OAI_NumberTheory_ABC_Effective_strict_cutoff
-- name    : OAI.NumberTheory.ABC.Effective.strict_cutoff
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T15:02:21.480972+00:00
-- url     : https://prove2.me/theorems/63a54977-5c9d-59c3-b430-138cfdb959c9
-- title:
--   §13.2 (the least multiplier) — beyond the cutoff the ratio is below its value at (1, 1, 2)
-- statement:
--   OpenAI, p. 60: “**The least multiplier.** Beyond the threshold in (1.1) the ratio $c/\mathrm{rad}(abc)^{1+\varepsilon}$ is at most one. The value at $(1,1,2)$ is $2^{-\varepsilon}$, so this estimate alone does not show that the maximum occurs below the threshold. To bound the same ratio by less than $2^{-\varepsilon}$ we use a smaller increment and the following cutoff.”
--
--   The statement: for every real $\delta > 0$ and every admissible triple $t = (a, b, c)$ of natural numbers (`Admissible t`: $a > 0$, $b > 0$, $a + b = c$, $a$ and $b$ coprime) with `cutoff δ` $\le c$, `ratio δ t` $<$ `ratio δ (1, 1, 2)`, where `ratio δ t` $= c/\mathrm{rad}(abc)^{1+\delta}$ ([`Def_ABCEffective`](https://prove2.me/theorems/3d0e4b22-25ed-53aa-8bcf-0809d03e97fd)). It is OpenAI's comparator statement `strict_cutoff`, unchanged apart from its docstring.
--
--   *Formalization note.* The paper's cutoff here is $B_\varepsilon = \max\{\mathrm{tow}_6(10^{15}(1+\lceil 2/\varepsilon\rceil)),\ 2^{\lceil 2+\varepsilon\rceil}\}$ and its conclusion is the bound $< 2^{-\varepsilon}$ for $c > B_\varepsilon$; the Lean's cutoff is its own `cutoff δ`, the hypothesis is $\mathrm{cutoff}\,\delta \le c$ where the paper has $c > B_\varepsilon$, and the conclusion compares with the ratio at the triple $(1, 1, 2)$, whose value the paper gives as $2^{-\varepsilon}$.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf, p. 60, §13.2 (the least multiplier); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveABC.lean (result family 383), Apache License 2.0

import Definitions.hex_3d.hex_0e.Def_ABCEffective

namespace OAI.NumberTheory.ABC.Effective

theorem strict_cutoff (δ : ℝ) (hδ : 0 < δ) (t : RawTriple)
    (ht : Admissible t) (hc : cutoff δ ≤ t.2.2) :
    ratio δ t < ratio δ (1, 1, 2) := by
  sorry

end OAI.NumberTheory.ABC.Effective
