-- Prove2me | Theorems.hex_69.hex_20.Thm_CongruencyTU_M03_TardosLoop_tardosVal_correct
-- name    : CongruencyTU.M03.TardosLoop.tardosVal_correct
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T02:35:51.188719+00:00
-- url     : https://prove2.me/theorems/692077a7-298d-505a-8ef4-7832402c7862
-- title:
--   Correctness of the Tardos variable-fixing elimination loop for bounded TU standard forms
-- statement:
--   For every feasible bounded totally unimodular standard-form system Az = h, z ≥ 0 and any integer objective w, tardosVal(A, h, w) returns the exact optimal value wᵀz using only small-cost kernel calls.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTU.M03.TardosLoop

theorem CongruencyTU.M03.TardosLoop.tardosVal_correct {r N : ℕ}
    (A : Matrix (Fin r) (Fin N) ℤ) (h : Fin r → ℤ) (w : Fin N → ℤ)
    (ht : A.IsTotallyUnimodular) (hf : ∃ z, StdFeasible A h z) (hbd : StdBounded A h) :
    ∃ z, StdMin A h w z ∧ tardosVal A h w = w ⬝ᵥ z := by sorry
