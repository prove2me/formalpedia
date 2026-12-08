-- Prove2me | Theorems.hex_a0.hex_52.Thm_Turing1936_prenex_form
-- name    : Turing1936.prenex_form
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:51.276029+00:00
-- url     : https://prove2.me/theorems/a052611f-96f7-56d9-805d-690a07de04a0
-- title:
--   Prenex form (Correction) (corrected: for the corrected Un(M); n = 4) — the corrected Un(M) has the form (I) with n = 4
-- statement:
--   For every machine $M$, the corrected $\mathrm{Un}(M)$ may be put in the form (I) $(u)(\exists x)(w)(\exists u_1)(\exists u_2)(\exists u_3)(\exists u_4)\mathfrak B$, $\mathfrak B$ containing no quantors: there is a formula of this form which is provably equivalent to $\mathrm{Un}(M)$.
--
--   Differences from the source:
--   - correction: Un(M) of §11 (p. 260) → the corrected Un(M) of the Correction (p. 544–545): (∃u)A(M) → (∃s)(∃t)R_{S₁}(s,t), A(M) = Q & (y)R_{S₀}(u,y) & I(u,u) & K_{q₁}(u) & Des(M), the new Inst with the frame clause over S₀…S_M, Des(M) a conjunction; reason: Turing's Correction (Proc. LMS (2) 43, 544–545): the original proof step 'Inst{qₐS_bS_dLq_c} & F⁽ⁿ⁺¹⁾ → (CCₙ → CCₙ₊₁) is provable' is false, as is the original Lemma 1's derivation
--   - reading: 'Un(M) may be put in the form (I) with n = 4' → some formula of form (I) with n = 4 is provably equivalent (⊢ Un(M) ↔ P) to Un(M); reason: prenex transformation is equivalence in the calculus
--   - reading: axiom Q, last conjunct as reproduced: [G(z,x) ∨ (G(x,y) & F(y,z)) & (F(x,y) ∨ F(z,y)) → (−F(x,z))] → [G(z,x) ∨ (G(x,y) & F(y,z)) ∨ (F(x,y) & F(z,y)) → (−F(x,z))]; reason: the abelard reproduction swaps & and ∨ symbols elsewhere; the ∨-reading is the one the proof of Lemma 1 needs (it yields −F(x,x) and −F(uᵃ,uᵇ) for b ≠ a+1) and is true under the interpretation G = 'precedes' on ℕ used in Lemma 2
--   - reading: Inst{qᵢSⱼSₖRqₘ}, Inst{qᵢSⱼSₖNqₘ}: 'other similarly constructed expressions' (p. 260) → R: antecedent F(y,y′), consequent I(x′,y′), frame exempting the z with F(z,y′); N: antecedent F(y,y′), consequent I(x′,y), frame exempting the z with F(z,y′); reason: the frame must exempt exactly the scanned square y; without equality it is named through its successor y′, as the L form names it through its predecessor
--   - reading: provable in the restricted functional calculus 𝔎 (Hilbert–Ackermann 1931, ch. 3) → Provable: tautology instances, H–A axioms (e) (x)A→A(y) and (f) A(y)→(∃x)A, modus ponens, rules (γ); formulas over predicate variables of every arity, no equality or function symbols, free variables allowed; reason: same provable formulae as H–A's calculus (both are complete for first-order logic without equality); H–A's substitution rules are admissible for the schematic axioms
-- source:
--   Turing, Proc. London Math. Soc. (2) 43, Prenex form (I) of the corrected Un(M) with n = 4 (Correction), p. 545

import Mathlib
import Definitions.hex_7f.hex_c3.Def_Turing1936_UnM

/-!
# Turing (1936/37): `Turing1936.prenex_form`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- Prenex form (Correction, p. 545): for every machine `M`, the corrected `Un(M)` may be put in
the form (I) (p. 263) with `n = 4`: it is provably equivalent to a formula
`(u)(∃x)(w)(∃u₁)(∃u₂)(∃u₃)(∃u₄)𝔅` with `𝔅` free of quantors. -/
theorem prenex_form (M : Machine) :
    ∃ P : Formula, IsPrenexI P 4 ∧ Provable (Formula.iff (unM M) P) := by sorry

end Turing1936
