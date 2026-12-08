-- Prove2me | Theorems.hex_4d.hex_06.Thm_Turing1936_entscheidungsproblem
-- name    : Turing1936.entscheidungsproblem
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:01.024826+00:00
-- url     : https://prove2.me/theorems/4d06ca33-1352-5732-bb0b-c15252ae83d5
-- title:
--   Theorem (§11) — the Entscheidungsproblem cannot be solved
-- statement:
--   There is no a-machine which, supplied (in the fixed systematic finite-alphabet notation of `Turing1936.Calculus`, on the input tape of §7) with any formula $\mathfrak A$ of the restricted functional calculus $\mathfrak K$, eventually says whether $\mathfrak A$ is provable: no machine, for every formula, eventually prints a verdict $s$ or $u$ whose first occurrence is $s$ exactly when the formula is provable.
--
--   Differences from the source:
--   - reading: 'no general process for determining whether a given formula 𝔄 is provable', 'no machine which … will eventually say whether 𝔄 is provable' → ¬ ∃ D, Decides D Formula.code Provable; reason: §8 (p. 248) equates 'general process' with 'machine'; the verdict format is §8's
--   - encoding: a formula supplied to a machine 'in a systematic notation with a finite number of symbols' (§9 II) → Formula.code: Polish notation over the letters x ′ P ) − & ∨ → ∀ ∃, on the §7 input tape; reason: the paper fixes no notation; any two systematic notations are translated into each other by a machine
--   - reading: provable in the restricted functional calculus 𝔎 (Hilbert–Ackermann 1931, ch. 3) → Provable: tautology instances, H–A axioms (e) (x)A→A(y) and (f) A(y)→(∃x)A, modus ponens, rules (γ); formulas over predicate variables of every arity, no equality or function symbols, free variables allowed; reason: same provable formulae as H–A's calculus (both are complete for first-order logic without equality); H–A's substitution rules are admissible for the schematic axioms
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
--   - encoding: 'will eventually say whether 𝔄 is provable' → Decides: started in q₁ on square 0 of the §7 tape bearing the input word on F-squares (e, e, word, ::), the machine eventually prints s or u, and its first such verdict is s exactly when the property holds; reason: §8's 𝒟 marks its input with s/u after a finite number of steps; where the verdict is printed is immaterial
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, Theorem (§11): the Entscheidungsproblem cannot be solved, p. 259

import Mathlib
import Definitions.hex_bf.hex_39.Def_Turing1936_Calculus

/-!
# Turing (1936/37): `Turing1936.entscheidungsproblem`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- The Entscheidungsproblem cannot be solved (§11, p. 259): there is no a-machine which,
supplied (in the fixed systematic notation `Formula.code`, on the tape of §7) with any formula
`𝔄` of the restricted functional calculus `𝔎`, eventually prints a verdict, the first verdict
being `s` exactly when `𝔄` is provable. -/
theorem entscheidungsproblem :
    ¬ ∃ D : Machine, Decides D Formula.code Provable := by sorry

end Turing1936
