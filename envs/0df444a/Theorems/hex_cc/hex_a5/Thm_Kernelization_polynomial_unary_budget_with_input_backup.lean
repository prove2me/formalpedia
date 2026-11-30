-- Prove2me | Theorems.hex_cc.hex_a5.Thm_Kernelization_polynomial_unary_budget_with_input_backup
-- name    : Kernelization.polynomial_unary_budget_with_input_backup
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T18:11:55.129922+00:00
-- url     : https://prove2.me/theorems/cca552f5-826c-518d-9615-eb26d3d25dfa
-- title:
--   Build a polynomial unary step budget and keep a copy of the input
-- statement:
--   Fix an alphabet, a marker, and an exponent d. There is a finite-stack program with three distinct designated stacks and distinct entry and exit labels. On every input word w in the input stack, it reaches the exit in at most (8d + 3)(|w| + 1)^(d + 1) charged steps. It restores the input stack, puts the same word on the backup stack, and places exactly (|w| + 1)^d copies of the marker on the fuel stack. Its local register is empty at entry and exit.
-- source:
--   Stack-machine implementation of the step-budget preparation used by the cutoff in Fomin, Lokshtanov, Saurabh and Zehavi, Kernelization: Theory of Parameterized Preprocessing (2019), Theorem 1.4, p. 9, https://assets.cambridge.org/97811070/57760/excerpt/9781107057760_excerpt.pdf#page=9. The explicit TM2 construction and its charged bound are formalization obligations.

import Mathlib

namespace Kernelization

open Turing

theorem polynomial_unary_budget_with_input_backup {A : Type} (seed : A) (d : ℕ) :
    ∃ (K L : Type) (eqK : DecidableEq K) (_ : Fintype K) (_ : Fintype L)
      (program : L → TM2.Stmt (fun _ : K => A) L (Option A))
      (start done : L) (input backup fuel : K),
      letI : DecidableEq K := eqK
      start ≠ done ∧ input ≠ backup ∧ input ≠ fuel ∧ backup ≠ fuel ∧
      ∀ w : List A, ∃ (steps : ℕ) (out : K → List A),
        steps ≤ (8*d+3)*(w.length+1)^(d+1) ∧
        (flip Option.bind (TM2.step program))^[steps]
          (some ⟨some start, none, fun k => if k = input then w else []⟩) =
          some ⟨some done, none, out⟩ ∧
        out input = w ∧ out backup = w ∧ out fuel = List.replicate ((w.length+1)^d) seed := by sorry

end Kernelization
