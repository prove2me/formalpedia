-- Prove2me | Theorems.hex_54.hex_79.Thm_TransducerLCU_mixSharedBranches
-- name    : TransducerLCU.mixSharedBranches
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-12T19:01:02.858806+00:00
-- url     : https://prove2.me/theorems/5479c09c-567e-5015-999b-123160b10b32
-- title:
--   Public mixing of branch-diagonal signal blocks with an additive matrix term
-- statement:
--   Consider a block-diagonal matrix with branch labels, a fixed slot label and signal basis state, and two extra branches that act as the identity at the fixed slot. For a public matrix $F$ of operator norm at most $1/2$ and public weights $v_j\ge0$ summing to at most $1/2$, there are public pre- and post-unitaries. The resulting zero-ancilla signal block is $F$ plus the weighted sum of the signal blocks of the ordinary branches. These unitaries are uniform over all branch matrices. This is the matrix part of exact LCU with a public offset.
-- source:
--   Auxiliary construction for https://arxiv.org/abs/2609.40073v1, Assumption 2.1, p. 10, and standard LCU.

import Mathlib
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

theorem TransducerLCU.mixSharedBranches
    (Sys Sig Ix Slots : Type) [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
    [Fintype Ix] [DecidableEq Ix] [Fintype Slots] [DecidableEq Slots]
    (sig0 : Sig) (seed : Slots) (F : Matrix Sys Sys ℂ) (v : Ix → ℝ)
    (hF : ‖F‖ ≤ 1 / 2) (hv : ∀ j, 0 ≤ v j) (hSum : ∑ j, v j ≤ 1 / 2) :
    let Spec := Slots × (Bool × Option (Option Ix))
    let R := (Sig × Sys) × Spec
    ∃ prep post : Matrix R R ℂ,
      prep ∈ Matrix.unitaryGroup R ℂ ∧ post ∈ Matrix.unitaryGroup R ℂ ∧
      ∀ M : Spec → Matrix (Sig × Sys) (Sig × Sys) ℂ,
        (∀ bit, M (seed, (bit, none)) = 1 ∧ M (seed, (bit, some none)) = 1) →
        (post * Matrix.blockDiagonal M * prep).submatrix
            (fun i : Sys => ((sig0, i), (seed, (false, none))))
            (fun i : Sys => ((sig0, i), (seed, (false, none)))) =
          F + ∑ j, (v j : ℂ) • blockOf (M (seed, (false, some (some j)))) sig0 := by sorry
