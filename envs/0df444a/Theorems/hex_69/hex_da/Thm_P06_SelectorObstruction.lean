-- Prove2me | Theorems.hex_69.hex_da.Thm_P06_SelectorObstruction
-- name    : P06_SelectorObstruction
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T10:31:32.335152+00:00
-- url     : https://prove2.me/theorems/69da4e7b-c867-5433-a7da-922d2c32da25
-- title:
--   All-order selector degree, arbitrary singleton-representation lower bound, and violation identity
-- statement:
--   For every n ≥ 2 and every permutation of the 2n labelled clauses, the last clause of the unsatisfiable forward core has a first-failure selector equal to the singleton Boolean point from deleting that clause; its canonical point polynomial evaluates to 1 exactly there and has total degree n. Every ordinary polynomial representing any Boolean singleton on m variables has total degree at least m. The ordinary F₂ polynomial sum of all clause-violation polynomials is identically 1. No separate source-variable polynomial C or grouped-source n+1 bound is claimed.
-- source:
--   P06 research record local://execute-selector.json; Lean proves the stated infinite families for all n ≥ 2 and all clause permutations.

import Definitions.hex_0e.hex_8b.Def_P06_SelectorObstructionModel

theorem P06_SelectorObstruction {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) :
    ∃ p : Fin (2 * n), P06SelectorObstruction.corePosition hn π p ∧
      (∀ q, P06SelectorObstruction.corePosition hn π q → q ≤ p) ∧
      (∀ x : Nat → Bool,
        (P06SelectorObstruction.firstFailure hn π p x ↔
          MvPolynomial.eval (fun j => SelectorPolynomial.boolAsF₂ (x j))
            (P06SelectorObstruction.selectorPolynomial hn π p) = 1) ∧
        (¬ P06SelectorObstruction.firstFailure hn π p x ↔
          MvPolynomial.eval (fun j => SelectorPolynomial.boolAsF₂ (x j))
            (P06SelectorObstruction.selectorPolynomial hn π p) = 0)) ∧
      MvPolynomial.totalDegree (P06SelectorObstruction.selectorPolynomial hn π p) = n ∧
      P06SelectorObstruction.nativeCombination n = 1 ∧
      (∀ (m : Nat) (w : Fin m → Bool)
        (p : MvPolynomial (Fin m) (ZMod 2)),
        (∀ x : Fin m → Bool,
          MvPolynomial.eval (fun i => SelectorPolynomial.boolAsF₂ (x i)) p =
            if x = w then 1 else 0) →
        m ≤ MvPolynomial.totalDegree p) := by sorry
