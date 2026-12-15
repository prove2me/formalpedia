-- Prove2me | Theorems.hex_96.hex_76.Thm_AugmentedRank_rounding
-- name    : AugmentedRank.rounding
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:23.061924+00:00
-- url     : https://prove2.me/theorems/967652d2-fb81-59fc-850a-6b256b2f7ba5
-- title:
--   Lemma 2.1 (rounding lemma)
-- statement:
--   **Lemma 2.1 (rounding lemma).** Assume `I^t = I^(t)` for `1 ≤ t ≤ N(I)`. For any list of `q` generators (given as `f` on a finite index set `T`, repetitions allowed) with exponent sum `v`, `x^{H(v)} ∈ I^{⌈q/2⌉}`.
--
--   _Role:_ part of a Lean formalisation of the main theorem of M. Nasernejad and J. T. Toledo, An augmented-rank criterion for normally torsion-freeness of square-free monomial ideals, arXiv:2612.01060: for a square-free monomial ideal I, if I^t = I^(t) for t up to ⌈r/2⌉ (r the mod-2 augmented rank), then I^t = I^(t) for all t. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/AugmentedRank/AugmentedRank/Rounding.lean#L82-L146

import Mathlib
import Definitions.hex_91.hex_25.Def_AR_Rounding

open Finset
open AugmentedRank
variable {n : ℕ}
variable (E : Finset (Finset (Fin n)))
variable {E}

theorem AugmentedRank.rounding (hyp : ∀ t, 1 ≤ t → t ≤ bound E → ∀ a, SymbMem E t a → PowMem E t a)
    {ι : Type*} (f : ι → Finset (Fin n)) (hf : ∀ j, f j ∈ E) (T : Finset ι) :
    PowMem E ((T.card + 1) / 2) (half (∑ j ∈ T, ind (f j))) := by sorry
