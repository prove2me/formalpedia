-- Prove2me | Theorems.hex_4c.hex_41.Thm_PvsNP_native_visit_effect_certificate_endpoint_iff
-- name    : PvsNP.native_visit_effect_certificate_endpoint_iff
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T20:22:27.403691+00:00
-- url     : https://prove2.me/theorems/4c414b68-72d6-5520-8062-7ce2aa3d20d3
-- title:
--   Work-tape visit effects characterize the native simulation endpoint
-- statement:
--   For every native multitape descriptor, input, and time bound, a transcript of state, input head, output mark, work heads and unary visit effects passes the displayed exact checks with a rejecting endpoint exactly when the native simulator fails the exact singleton-output-and-halt test. No previous-write times or read symbols are supplied by the transcript.
-- source:
--   Native multitape Turing machine trace verification

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

open Function Turing.MultiTapeTM.Universal
set_option autoImplicit false

theorem PvsNP.native_visit_effect_certificate_endpoint_iff (d : Desc) (x : List ℕ) (limit : ℕ) :
    let emit := fun (mark : Option Bool) (value : Option ℕ) =>
      match value with
      | none => mark
      | some a => if mark = none ∧ a = 1 then some true else some false
    (∃ (state : ℕ → Option ℕ) (input : ℕ → ℕ) (mark : ℕ → Option Bool)
      (head : Fin d.tapes → ℕ → ℤ) (effect : Fin d.tapes → ℕ → Option ℕ → Option ℕ),
      state 0 = some d.q₀ ∧ input 0 = 1 ∧ mark 0 = none ∧ (∀ k, head k 0 = 0) ∧
      (∀ time < limit,
        let read := fun k : Fin d.tapes => (List.range time).foldl (fun value step =>
          if head k time = head k step then effect k step value else value) none
        let stop : Act := ⟨.zero, [], none, none⟩
        let act : Act := match state time with
          | none => stop
          | some q =>
            match d.table.find? (fun row : Key × Act =>
                row.1 = ⟨q, inputSymbol x (input time), List.ofFn read⟩) with
            | none => stop
            | some row => row.2
        state (time + 1) = act.state ∧
        input (time + 1) = moveInput (input time) (inputSymbol x (input time)) act.inputTape ∧
        mark (time + 1) = emit (mark time) act.output ∧
        ∀ k : Fin d.tapes,
          let localAct := act.workTapes[k.val]?.getD (none, .zero)
          effect k time (read k) = localAct.1.getD (read k) ∧
          head k (time + 1) = head k time +
            (match localAct.2 with | .neg => -1 | .zero => 0 | .pos => 1)) ∧
      ¬ (mark limit = some true ∧ (state limit).isNone = true)) ↔
    simulate d x limit ≠ ([1], true) := by sorry
