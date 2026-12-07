-- Prove2me | Theorems.hex_81.hex_7c.Thm_PvsNP_BlindSweepTimingMatrix_repeated_interval_clock_sound
-- name    : PvsNP.BlindSweepTimingMatrix.repeated_interval_clock_sound
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T09:00:46.84487+00:00
-- url     : https://prove2.me/theorems/817c6e1f-6bab-5214-bda2-a184e3dd529a
-- title:
--   Max-plus powers certify a uniform time bound over all fillings of a read-only block
-- statement:
--   For each incoming port and cell letter, give a deterministic partial transfer to an outgoing port with a natural-number duration. Every position in a block of length $n$ may independently contain any allowed letter. Route failed or unsupported transfers into one absorbing failure port. Build the one-cell max-plus matrix and take its $n$th power by repeated squaring, using a list containing all ports. If the resulting matrix has no entry from the start port to failure and every entry from the start port to an ordinary port is at most $B$, every compatible filling has a concrete successful run of duration at most $B$.
-- source:
--   Finite-interval timing analysis for the recorded halting-gap setting, https://prove2.me/theorems/c3c13f23-ea79-592a-a993-b2f939db137a .

import Definitions.hex_f0.hex_28.Def_PvsNP_BlindSweepTimingMatrix

set_option autoImplicit false

open PvsNP.BlindSweepTimingMatrix

theorem PvsNP.BlindSweepTimingMatrix.repeated_interval_clock_sound {Q A : Type} [DecidableEq Q] (cell : Q → A → Option (Q × ℕ))
    (ports : List (Q ⊕ Unit)) (all : ∀ q, q ∈ ports) (letters : List A)
    (count : ℕ) (start : Q) (budget : ℕ) (w : List A)
    (fits : Fits (List.replicate count letters) w) :
    let matrix := power ports (atom (totalize cell) letters) count
    matrix (.inl start) (.inr ()) = none →
      (∀ (finish : Q) (duration : ℕ), matrix (.inl start) (.inl finish) = some duration →
        duration ≤ budget) →
      ∃ (finish : Q) (ticks : ℕ), run cell w start = some (finish,ticks) ∧ ticks ≤ budget := by sorry
