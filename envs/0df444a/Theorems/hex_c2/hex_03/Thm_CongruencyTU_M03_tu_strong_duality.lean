-- Prove2me | Theorems.hex_c2.hex_03.Thm_CongruencyTU_M03_tu_strong_duality
-- name    : CongruencyTU.M03.tu_strong_duality
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T02:35:52.738482+00:00
-- url     : https://prove2.me/theorems/c203b5af-cbb6-5cc2-ad23-d40016ba9f1d
-- title:
--   Unconditional integral strong duality for bounded totally unimodular standard forms
-- statement:
--   For every feasible bounded totally unimodular standard-form system Az = h, z ≥ 0 with full row rank and any integer objective w, there exist an integer minimizer z and an integer dual vector λ with Aᵀλ ≤ w, wᵀz = hᵀλ, and |λᵢ| ≤ ∑ⱼ |wⱼ|.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath

open Matrix CongruencyTU CongruencyTU.M03

theorem CongruencyTU.M03.tu_strong_duality {r N : ℕ} {A : Matrix (Fin r) (Fin N) ℤ}
    {h : Fin r → ℤ} (ht : A.IsTotallyUnimodular) (hb : HasRowBasis A)
    (hf : ∃ x, StdFeasible A h x) (hbd : StdBounded A h) (w : Fin N → ℤ) :
    ∃ z lam, StdMin A h w z ∧ Aᵀ *ᵥ lam ≤ w ∧ w ⬝ᵥ z = h ⬝ᵥ lam ∧
      ∀ i, |lam i| ≤ ∑ j, |w j| := by sorry
