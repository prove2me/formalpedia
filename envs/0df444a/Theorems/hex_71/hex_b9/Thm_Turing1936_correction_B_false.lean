-- Prove2me | Theorems.hex_71.hex_b9.Thm_Turing1936_correction_B_false
-- name    : Turing1936.correction_B_false
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:07.261218+00:00
-- url     : https://prove2.me/theorems/71b9f70a-38f3-5b2f-a214-812ba564d80a
-- title:
--   Correction (B) is false — no rule turns the rule of formation of (aₙ, bₙ) into a D.N for α
-- statement:
--   Under the convention that the expansions of numbers $m/2^n$ terminate with zeros, there is no rule (computable function $f$ of an integral variable) which, given the rule of formation of any sequence $a_n,b_n$ as in (A) (an index $r$ of it), yields a D.N $f(r)$ of a machine computing the number $\alpha$ of (A), i.e. a satisfactory $f(r)$ whose sequence is the terminating binary expansion of the fractional part of $\alpha$.
--
--   Differences from the source:
--   - reading: 'give a rule which associates with each positive integer n two rationals aₙ, bₙ' (Correction, p. 545) → a computable ρ : ℕ → ℕ (first definition) with (aₙ, bₙ) decoded from ρ(n) by Nat.unpair and a fixed enumeration of ℚ; the conditions for n ≥ 1; reason: 'rule' = computable function, as in §8 ('general process' = machine)
--   - reading: 'the rule of formation of the sequence aₙ, bₙ' and 'a rule whereby … we can obtain a D.N.' (Correction, p. 545) → an index r: a satisfactory number whose sequence α has infinitely many 0s with ρ = γ(α, ·); the D.N is f(r) for a computable f (first definition); reason: a rule is given to a machine by a D.N of a machine computing it
--   - reading: 'a D.N. for a machine to compute α', with the convention that the decimals of m/2ⁿ terminate with zeros → f(r) is satisfactory and its sequence is the terminating binary expansion of the fractional part of α; reason: a computable number differs by an integer from the number computed (§2); the convention makes the expansion unique
--   - reading: γ(α, n): the number of 1s between the n-th and (n+1)-th 0 of α, for n an integer → gammaFn, n = 0, 1, 2, …, the '0-th 0' being the start of α; reason: the paper does not say where n starts; with this convention every φ : ℕ → ℕ arises
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
-- source:
--   Turing, Proc. London Math. Soc. (2) 43, Correction: (B) is false under the terminating-decimal convention, p. 545-546

import Mathlib
import Definitions.hex_56.hex_bb.Def_Turing1936_Analysis

/-!
# Turing (1936/37): `Turing1936.correction_B_false`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- Correction (Proc. LMS (2) 43, pp. 545–546): (B) is false under the convention that the
expansions of numbers `m/2ⁿ` terminate with zeros. There is no rule (computable function `f` of
an integral variable) which, given the rule of formation (an index `r`) of any sequence
`aₙ, bₙ` as in (A), yields a D.N `f(r)` of a machine computing the number `α` of (A), i.e. a
satisfactory `f(r)` whose sequence is the terminating binary expansion of the fractional part of
`α`. -/
theorem correction_B_false :
    ¬ ∃ f : ℕ → ℕ, CompFn f ∧
      ∀ (r : ℕ) (ρ : ℕ → ℕ), IsRuleIndex r ρ → IsNestedRule ρ →
        Satisfactory (f r) ∧
        ∀ α : ℝ, (∀ n : ℕ, 1 ≤ n → (ruleA ρ n : ℝ) ≤ α ∧ α ≤ (ruleB ρ n : ℝ)) →
          dnSeq (f r) = binExpansion (Int.fract α) := by sorry

end Turing1936
