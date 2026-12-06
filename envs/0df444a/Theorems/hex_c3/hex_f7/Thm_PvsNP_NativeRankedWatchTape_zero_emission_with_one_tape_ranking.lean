-- Prove2me | Theorems.hex_c3.hex_f7.Thm_PvsNP_NativeRankedWatchTape_zero_emission_with_one_tape_ranking
-- name    : PvsNP.NativeRankedWatchTape.zero_emission_with_one_tape_ranking
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T05:29:02.696847+00:00
-- url     : https://prove2.me/theorems/c3f793b9-5948-5ca4-93f7-d26e3e47fe03
-- title:
--   A ranking on one watched work tape can certify bounded native zero emission
-- statement:
--   Fix a deterministic native machine, explicit input and a clock $T$. Its full work-tape tuple has a declared finite alphabet for each tape, with blank initially allowed and every listed write staying in the corresponding alphabet. Watch one tape, the input-head position and the control state. The certificate gives an invariant on these observations and a positive natural rank on the invariant, with initial rank at most $T$.
--
--   For every observation in the invariant and every allowed simultaneous read tuple consistent with the watched tape, use the native first-match transition. It must either emit zero, or preserve the invariant on the new observation and strictly lower its rank. Then the genuine native run emits zero within the first $T$ ticks. The unobserved work tapes may be arbitrarily large. A missing row is treated as the native silent halt, so it cannot serve as the target event.
-- source:
--   Finite-alphabet projection of a native step and bounded-event ranking. Related ranking with invariants: https://theory.stanford.edu/~arbrad/papers/lr.pdf .

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

open Turing.MultiTapeTM.Universal

theorem PvsNP.NativeRankedWatchTape.zero_emission_with_one_tape_ranking (d : Desc) (x : List ℕ) (T : ℕ)
    (index : Fin d.tapes) (alphabets : List (Finset (Option ℕ)))
    (width : alphabets.length = d.tapes)
    (blankAllowed : ∀ A ∈ alphabets, none ∈ A)
    (rowsWithin : ∀ row ∈ d.table, ∀ pair ∈ alphabets.zip row.2.workTapes,
      ∀ symbol, pair.2.1 = some symbol → symbol ∈ pair.1)
    (invariant : (Option ℕ × ℕ × Tape) → Prop)
    (rank : (Option ℕ × ℕ × Tape) → ℕ)
    (initial : invariant (some d.q₀, 1, ⟨0, [], []⟩))
    (budget : rank (some d.q₀, 1, ⟨0, [], []⟩) ≤ T)
    (positive : ∀ v, invariant v → 0 < rank v)
    (progress : ∀ v reads, invariant v →
      List.Forall₂ (fun A symbol => symbol ∈ A) alphabets reads →
      reads[index.val]? = some v.2.2.read →
      let given := inputSymbol x v.2.1
      let stop : Act := ⟨.zero, [], none, none⟩
      let act := match v.1 with
        | none => stop
        | some q =>
          match d.table.find? (fun entry : Key × Act => entry.1 = Key.mk q given reads) with
          | none => stop
          | some entry => entry.2
      let next : Option ℕ × ℕ × Tape :=
        (act.state, moveInput v.2.1 given act.inputTape,
          v.2.2.apply (act.workTapes[index.val]?.getD (none, .zero)))
      act.output = some 0 ∨ (invariant next ∧ rank next < rank v)) :
    0 ∈ (simulate d x T).1 := by sorry
