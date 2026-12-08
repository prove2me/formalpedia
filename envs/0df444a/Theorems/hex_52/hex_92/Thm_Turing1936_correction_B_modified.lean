-- Prove2me | Theorems.hex_52.hex_92.Thm_Turing1936_correction_B_modified
-- name    : Turing1936.correction_B_modified
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:07.630559+00:00
-- url     : https://prove2.me/theorems/5292acb2-2244-533f-be06-2c1c999502f3
-- title:
--   Correction — (B) holds under the modified correspondence
-- statement:
--   With computable sequences $i\,1^n\,0\,c_1c_2\dots$ read as the real numbers $(2i-1)n+\sum_{r\ge1}(2c_r-1)(2/3)^r$, (B) holds: there is a rule (computable function $f$ of an integral variable) which, given the rule of formation (an index $r$) of any sequence $a_n,b_n$ as in (A), yields a satisfactory D.N $f(r)$ whose sequence has the form $i\,1^n\,0\,c_1c_2\dots$ and corresponds to the number $\alpha$ of (A).
--
--   Differences from the source:
--   - reading: 'give a rule which associates with each positive integer n two rationals aₙ, bₙ' (Correction, p. 545) → a computable ρ : ℕ → ℕ (first definition) with (aₙ, bₙ) decoded from ρ(n) by Nat.unpair and a fixed enumeration of ℚ; the conditions for n ≥ 1; reason: 'rule' = computable function, as in §8 ('general process' = machine)
--   - reading: 'the rule of formation of the sequence aₙ, bₙ' and 'a rule whereby … we can obtain a D.N.' (Correction, p. 545) → an index r: a satisfactory number whose sequence α has infinitely many 0s with ρ = γ(α, ·); the D.N is f(r) for a computable f (first definition); reason: a rule is given to a machine by a D.N of a machine computing it
--   - reading: 'if the machine which computes β is regarded as computing also this real number then (B) holds' → f(r) is satisfactory, its sequence has the form i 1ⁿ 0 c₁ c₂ … and its value under the modified correspondence is α; reason: the Correction's definition of the modified correspondence
--   - reading: γ(α, n): the number of 1s between the n-th and (n+1)-th 0 of α, for n an integer → gammaFn, n = 0, 1, 2, …, the '0-th 0' being the start of α; reason: the paper does not say where n starts; with this convention every φ : ℕ → ℕ arises
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
-- source:
--   Turing, Proc. London Math. Soc. (2) 43, Correction: (B) holds under the modified correspondence, p. 546

import Mathlib
import Definitions.hex_56.hex_bb.Def_Turing1936_Analysis

/-!
# Turing (1936/37): `Turing1936.correction_B_modified`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- Correction (Proc. LMS (2) 43, p. 546): (B) holds under the modified correspondence. There is a
rule (computable function `f` of an integral variable) which, given the rule of formation (an
index `r`) of any sequence `aₙ, bₙ` as in (A), yields a D.N `f(r)` of a circle-free machine whose
sequence `i 1ⁿ 0 c₁ c₂ …` corresponds to the number `α` of (A) under
`(2i − 1)n + Σ_{r ≥ 1} (2c_r − 1)(2/3)^r`. -/
theorem correction_B_modified :
    ∃ f : ℕ → ℕ, CompFn f ∧
      ∀ (r : ℕ) (ρ : ℕ → ℕ), IsRuleIndex r ρ → IsNestedRule ρ →
        Satisfactory (f r) ∧ HasModForm (dnSeq (f r)) ∧
        ∀ α : ℝ, (∀ n : ℕ, 1 ≤ n → (ruleA ρ n : ℝ) ≤ α ∧ α ≤ (ruleB ρ n : ℝ)) →
          modVal (dnSeq (f r)) = α := by sorry

end Turing1936
