-- Prove2me | Theorems.hex_90.hex_4e.Thm_PvsNP_NativeSpatialTableau_native_diagonal_iff_finite_coordinate_certificate
-- name    : PvsNP.NativeSpatialTableau.native_diagonal_iff_finite_coordinate_certificate
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T14:29:22.118597+00:00
-- url     : https://prove2.me/theorems/904ecfb6-7ae1-5b3f-915f-f93f3bd7243d
-- title:
--   A finite coordinate certificate for exact native diagonal nonmatching
-- statement:
--   A bounded native multitape simulation fails to halt with output exactly [1] if and only if there are rows of local coordinates obeying the finite cone checks. Each row carries the native control, input position, three-valued output mark, and the symbol and head flag at each work coordinate. The checks only query positions within distance t at time t. A proposed read is checked at the marked head, and the native first-match transition changes the old head cell and moves the head flag at most one position. The terminal output mark and halted flag certify nonmatching. The statement applies to arbitrary descriptions and binary or other numeric inputs.
-- source:
--   The official P vs NP recorded native diagonal, with the native semantics left unchanged. https://prove2.me/theorems/7562e912-681a-55c0-aea8-53c3088fd563

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

open Turing.MultiTapeTM.Universal

theorem PvsNP.NativeSpatialTableau.native_diagonal_iff_finite_coordinate_certificate
    (d : Desc) (x : List ℕ) (T : ℕ) :
    let inside := fun (t : ℕ) (p : ℤ) => -(t : ℤ) ≤ p ∧ p ≤ t
    let stop : Act := ⟨.zero, [], none, none⟩
    let action := fun (state : Option ℕ) (input : Option ℕ) (reads : List (Option ℕ)) =>
      match state with
      | none => stop
      | some q => ((d.table.find? (fun (row : Key × Act) => row.1 = (⟨q, input, reads⟩ : Key))).map Prod.snd).getD stop
    let emit := fun (mark : Option Bool) (symbol : Option ℕ) =>
      match symbol with
      | none => mark
      | some s => some (decide (mark = none ∧ s = 1))
    simulate d x T ≠ ([1], true) ↔
      ∃ (state : ℕ → Option ℕ) (inputPos : ℕ → ℕ) (mark : ℕ → Option Bool)
        (cells : ℕ → Fin d.tapes → ℤ → Option ℕ) (heads : ℕ → Fin d.tapes → ℤ → Bool)
        (read : ℕ → Fin d.tapes → Option ℕ),
        state 0 = some d.q₀ ∧ inputPos 0 = 1 ∧ mark 0 = none ∧
        (∀ i, cells 0 i 0 = none ∧ heads 0 i 0 = true) ∧
        (∀ t < T,
          let sym := inputSymbol x (inputPos t)
          let a := action (state t) sym (List.ofFn (read t))
          let tapeAction (i : Fin d.tapes) : Option (Option ℕ) × SignType :=
            a.workTapes[i.val]?.getD (none, .zero)
          let oldCell := fun i p => if inside t p then cells t i p else none
          let oldHead := fun i p => if inside t p then heads t i p else false
          (∀ i p, inside t p → heads t i p = true → read t i = cells t i p) ∧
          state (t+1) = a.state ∧
          inputPos (t+1) = moveInput (inputPos t) sym a.inputTape ∧
          mark (t+1) = emit (mark t) a.output ∧
          (∀ i p, inside (t+1) p →
            cells (t+1) i p =
              if oldHead i p then (tapeAction i).1.getD (oldCell i p) else oldCell i p) ∧
          (∀ i p, inside (t+1) p →
            heads (t+1) i p = oldHead i (p - ((tapeAction i).2 : ℤ)))) ∧
        ¬ (mark T = some true ∧ (state T).isNone = true) := by
  sorry
