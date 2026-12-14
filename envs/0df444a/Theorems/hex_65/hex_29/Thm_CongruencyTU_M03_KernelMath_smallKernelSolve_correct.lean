-- Prove2me | Theorems.hex_65.hex_29.Thm_CongruencyTU_M03_KernelMath_smallKernelSolve_correct
-- name    : CongruencyTU.M03.KernelMath.smallKernelSolve_correct
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T02:35:51.220094+00:00
-- url     : https://prove2.me/theorems/6529c766-e568-52e4-937a-77fe3ea72597
-- title:
--   Correctness of the pure-integer small-data primal-dual TU LP kernel
-- statement:
--   For any feasible bounded totally unimodular standard-form system Az = h, z ≥ 0 with full row rank and any integer cost w, smallKernelSolve(A, h, w) returns integral primal z and dual λ satisfying Az = h, z ≥ 0, Aᵀλ ≤ w, and wᵀz = hᵀλ.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTU.M03.KernelMath

theorem CongruencyTU.M03.KernelMath.smallKernelSolve_correct {r N : ℕ}
    {A : Matrix (Fin r) (Fin N) ℤ} {h : Fin r → ℤ} {w : Fin N → ℤ}
    (ht : A.IsTotallyUnimodular) (hb : HasRowBasis A)
    (hf : ∃ x, StdFeasible A h x) (hbd : StdBounded A h) :
    let (z, lam) := smallKernelSolve A h w
    StdFeasible A h z ∧ Aᵀ *ᵥ lam ≤ w ∧ w ⬝ᵥ z = h ⬝ᵥ lam := by sorry
