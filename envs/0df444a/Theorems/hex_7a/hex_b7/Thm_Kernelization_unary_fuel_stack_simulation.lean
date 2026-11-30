-- Prove2me | Theorems.hex_7a.hex_b7.Thm_Kernelization_unary_fuel_stack_simulation
-- name    : Kernelization.unary_fuel_stack_simulation
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T16:59:13.850574+00:00
-- url     : https://prove2.me/theorems/7ab7e9aa-114b-5c6d-ada2-58a6c75ec2ad
-- title:
--   Add an exact unary step budget to a multistack machine
-- statement:
--   For any Mathlib multistack machine program, add a stack of unary fuel without changing the original label type or the original stack alphabets. A charged step with fuel present spends one marker and performs exactly the original step on the retained state and stacks. A call at an active label with empty fuel halts with a false flag and preserves the original control data and stacks. An exact n-step run prefix lifts to n steps with n fuel markers consumed. The theorem starts with the fuel already on the new stack.
-- source:
--   Formalization of the bounded simulation component of Theorem 1.4, p. 9, in Fomin, Lokshtanov, Saurabh and Zehavi, Kernelization (2019), https://assets.cambridge.org/97811070/57760/excerpt/9781107057760_excerpt.pdf#page=9. Uses Mathlib's TM2 model.

import Mathlib

namespace Kernelization

open Turing

theorem unary_fuel_stack_simulation {K Λ σ : Type} [DecidableEq K]
    (Γ : K → Type) (M : Λ → TM2.Stmt Γ Λ σ) :
    let A := fun key : Option K => match key with | some k => Γ k | none => Unit
    ∃ (program : Λ → TM2.Stmt A Λ (σ × Bool))
      (lift : TM2.Cfg Γ Λ σ → List Unit → Bool → TM2.Cfg A Λ (σ × Bool)),
      (∀ c fuel flag, (lift c fuel flag).l = c.l ∧ (lift c fuel flag).var = (c.var, flag) ∧
        (lift c fuel flag).stk none = fuel ∧ ∀ k, (lift c fuel flag).stk (some k) = c.stk k) ∧
      (∀ a b fuel flag, TM2.step M a = some b →
        TM2.step program (lift a (() :: fuel) flag) = some (lift b fuel true)) ∧
      (∀ a flag, a.l.isSome →
        TM2.step program (lift a [] flag) = some { lift a [] false with l := none }) ∧
      (∀ (n extra : ℕ) (a b : TM2.Cfg Γ Λ σ),
        (flip Option.bind (TM2.step M))^[n] (some a) = some b →
        (flip Option.bind (TM2.step program))^[n]
          (some (lift a (List.replicate (n + extra) ()) true)) =
          some (lift b (List.replicate extra ()) true)) := by sorry

end Kernelization
