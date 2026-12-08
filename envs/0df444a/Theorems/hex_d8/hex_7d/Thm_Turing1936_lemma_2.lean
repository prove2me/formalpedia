-- Prove2me | Theorems.hex_d8.hex_7d.Thm_Turing1936_lemma_2
-- name    : Turing1936.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:54.922654+00:00
-- url     : https://prove2.me/theorems/d87d2999-7562-55f8-99f5-cfea9103389e
-- title:
--   Lemma 2 (§11) (corrected: for the corrected Un(M) of the Correction) — if the (corrected) Un(M) is provable, then 0 appears on M's tape
-- statement:
--   For every machine $M$: if the corrected $\mathrm{Un}(M)$ is provable in the restricted functional calculus, then $S_1$ (the figure $0$) appears on the tape in some complete configuration of $M$ (started on a blank tape).
--
--   Differences from the source:
--   - correction: Un(M) of §11 (p. 260) → the corrected Un(M) of the Correction (p. 544–545): (∃u)A(M) → (∃s)(∃t)R_{S₁}(s,t), A(M) = Q & (y)R_{S₀}(u,y) & I(u,u) & K_{q₁}(u) & Des(M), the new Inst with the frame clause over S₀…S_M, Des(M) a conjunction; reason: Turing's Correction (Proc. LMS (2) 43, 544–545): the original proof step 'Inst{qₐS_bS_dLq_c} & F⁽ⁿ⁺¹⁾ → (CCₙ → CCₙ₊₁) is provable' is false, as is the original Lemma 1's derivation
--   - reading: axiom Q, last conjunct as reproduced: [G(z,x) ∨ (G(x,y) & F(y,z)) & (F(x,y) ∨ F(z,y)) → (−F(x,z))] → [G(z,x) ∨ (G(x,y) & F(y,z)) ∨ (F(x,y) & F(z,y)) → (−F(x,z))]; reason: the abelard reproduction swaps & and ∨ symbols elsewhere; the ∨-reading is the one the proof of Lemma 1 needs (it yields −F(x,x) and −F(uᵃ,uᵇ) for b ≠ a+1) and is true under the interpretation G = 'precedes' on ℕ used in Lemma 2
--   - reading: Inst{qᵢSⱼSₖRqₘ}, Inst{qᵢSⱼSₖNqₘ}: 'other similarly constructed expressions' (p. 260) → R: antecedent F(y,y′), consequent I(x′,y′), frame exempting the z with F(z,y′); N: antecedent F(y,y′), consequent I(x′,y), frame exempting the z with F(z,y′); reason: the frame must exempt exactly the scanned square y; without equality it is named through its successor y′, as the L form names it through its predecessor
--   - reading: provable in the restricted functional calculus 𝔎 (Hilbert–Ackermann 1931, ch. 3) → Provable: tautology instances, H–A axioms (e) (x)A→A(y) and (f) A(y)→(∃x)A, modus ponens, rules (γ); formulas over predicate variables of every arity, no equality or function symbols, free variables allowed; reason: same provable formulae as H–A's calculus (both are complete for first-order logic without equality); H–A's substitution rules are admissible for the schematic axioms
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, Lemma 2, p. 262

import Mathlib
import Definitions.hex_7f.hex_c3.Def_Turing1936_UnM

/-!
# Turing (1936/37): `Turing1936.lemma_2`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- Lemma 2 (§11, p. 262, for the corrected `Un(M)` of the Correction, pp. 544–545): if `Un(M)` is
provable, then `S₁` (the figure `0`) appears on the tape in some complete configuration of
`M`. -/
theorem lemma_2 (M : Machine) (h : Provable (unM M)) : M.ZeroAppearsOnTape := by sorry

end Turing1936
