-- Prove2me | Theorems.hex_a8.hex_38.Thm_OAI_NumberTheory_ABC_Effective_primrec_optimum
-- name    : OAI.NumberTheory.ABC.Effective.primrec_optimum
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T15:02:50.210594+00:00
-- url     : https://prove2.me/theorems/a838ad76-81ce-5377-972a-2d7429cca30e
-- title:
--   §13.2 (the least multiplier) — the q-th power of the Lean's optimum and its dyadic digits are primitive recursive
-- statement:
--   OpenAI, p. 60: “Factor each product $abc$ and compare the rational numbers $c^v/\mathrm{rad}(abc)^{u+v}$ by cross multiplication. The positive $v$th root of their maximum is the least $K_\varepsilon$.” And, on p. 1: “For rational $\varepsilon > 0$ the least possible $K_\varepsilon$ is computable.”
--
--   The statement: there are functions `power : ℕ → ℕ → ℕ × ℕ` and `digits : ℕ × ℕ → ℕ → ℕ`, both `Primrec₂`, such that for all positive natural numbers $p, q$, writing $\delta = p/q$ and $v =$ `power p q`: $v_2 > 0$; `optimum δ` raised to the power $q$ equals $v_1/v_2$ (as reals); `optimum δ` is the $q$-th root $(v_1/v_2)^{1/q}$ (real power); and for every $n$, `digits (p, q) n` $= \lfloor \mathrm{optimum}\,\delta \cdot 2^n \rfloor$ (natural-number floor). It is OpenAI's comparator statement `primrec_optimum`, unchanged apart from its docstring.
--
--   *Formalization note.* The paper's cutoff $B_\varepsilon$ does not occur in the Lean: `optimum δ` is the supremum over the triples with $c <$ the Lean's own `cutoff δ`, and this statement does not say that it is the least multiplier ([`optimal_multiplier`](https://prove2.me/theorems/9579a4f5-b5d0-59b9-81eb-4c05c3ee7ea7) does). The paper says the least multiplier is computable and that it is the positive $v$th root of a maximum of rational numbers; the Lean asserts primitive recursiveness of an exact rational form of the $q$-th power of the optimum, of the Lean's `optimum δ`, and of its dyadic approximations at every precision, none of which is printed.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf, p. 60, §13.2 (the least multiplier); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveABC.lean (result family 383), Apache License 2.0

import Mathlib.Computability.Primrec.Basic
import Definitions.hex_3d.hex_0e.Def_ABCEffective

namespace OAI.NumberTheory.ABC.Effective

theorem primrec_optimum :
    ∃ (power : ℕ → ℕ → ℕ × ℕ) (digits : ℕ × ℕ → ℕ → ℕ),
      Primrec₂ power ∧ Primrec₂ digits ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        let v := power p q
        0 < v.2 ∧ optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
        optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
        ∀ n : ℕ, digits (p, q) n = ⌊optimum δ * 2 ^ n⌋₊ := by
  sorry

end OAI.NumberTheory.ABC.Effective
