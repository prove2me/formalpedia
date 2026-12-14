-- Prove2me | Theorems.hex_81.hex_fe.Thm_CongruencyTU_M03_TardosLoop_rowSolveMath_correct
-- name    : CongruencyTU.M03.TardosLoop.rowSolveMath_correct
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T02:35:50.505582+00:00
-- url     : https://prove2.me/theorems/81fe228d-38f4-565e-94d0-0cd4fc4eff84
-- title:
--   Correctness of the pure-integer strongly polynomial RowSolver algorithm
-- statement:
--   For every feasible totally unimodular inequality system Tx ≤ b and any objective c equal to 0 or −Tᵢ for some row i, rowSolveMath(T, b, c) returns an exact integer minimizer x of cᵀx over Tx ≤ b.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTU.M03.TardosLoop

theorem CongruencyTU.M03.TardosLoop.rowSolveMath_correct {k n : ℕ}
    {T : Matrix (Fin k) (Fin n) ℤ} {b : Fin k → ℤ} {c : Fin n → ℤ}
    (ht : T.IsTotallyUnimodular) (hf : ∃ z, T *ᵥ z ≤ b)
    (hc : c = 0 ∨ ∃ i, T i = -c) :
    let x := rowSolveMath T b c
    T *ᵥ x ≤ b ∧ ∀ z, T *ᵥ z ≤ b → c ⬝ᵥ x ≤ c ⬝ᵥ z := by sorry
