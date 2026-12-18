-- Prove2me | Theorems.hex_59.hex_87.Thm_P06_SelectedSlotFiniteFieldWitnessResult
-- name    : P06_SelectedSlotFiniteFieldWitnessResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T11:56:49.386353+00:00
-- url     : https://prove2.me/theorems/5987a212-dc88-567c-8add-e1f1eb503e18
-- title:
--   A nonzero bounded-degree selected-slot residual excludes ordinary repairs
-- statement:
--   Let K be any finite field. Given a polynomial p in k selected variables with coefficients that are polynomials in m remaining variables, fix a Boolean assignment a to the selected variables. If the resulting residual is nonzero and its degree in each remaining variable is strictly smaller than |K|, there is an actual K-valued assignment u to the remaining variables at which the residual is nonzero. Consequently, no polynomial repair over the ambient coefficient ring can vanish at the zero source assignment and specialize at the selected Boolean relations X_i²−X_i to p.
-- source:
--   P06 selected-slot repair research; finite-field evaluation and ordinary-repair counter-witness bridge.

import Definitions.hex_94.hex_9c.Def_P06_SelectedSlotFiniteFieldCounterwitness

theorem P06_SelectedSlotFiniteFieldWitnessResult {K : Type*} [Field K] [Fintype K] {k m : ℕ}
    (p : MvPolynomial (Fin k) (MvPolynomial (Fin m) K))
    (a : Fin k → Bool)
    (hres : evalBoolean a p ≠ 0)
    (hdeg : ∀ j : Fin m, (evalBoolean a p).degreeOf j < Fintype.card K) :
    ∃ u : Fin m → K,
      MvPolynomial.eval u (evalBoolean a p) ≠ 0 ∧
      ¬ ∃ repair : MvPolynomial (Fin k)
          (MvPolynomial (Fin k) (MvPolynomial (Fin m) K)),
          MvPolynomial.eval (fun _ => (0 :
            MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) repair = 0 ∧
          MvPolynomial.eval (fun i =>
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
              MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) repair = p := by sorry
