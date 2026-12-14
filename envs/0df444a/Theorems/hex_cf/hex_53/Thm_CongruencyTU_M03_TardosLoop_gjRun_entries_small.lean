-- Prove2me | Theorems.hex_cf.hex_53.Thm_CongruencyTU_M03_TardosLoop_gjRun_entries_small
-- name    : CongruencyTU.M03.TardosLoop.gjRun_entries_small
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T21:16:21.142724+00:00
-- url     : https://prove2.me/theorems/cf53b949-eabe-50f7-8c14-4827b2640f7f
-- title:
--   Gauss-Jordan elimination on a TU matrix keeps both M and E in {-1, 0, 1}
-- statement:
--   For any totally unimodular integer matrix A, every entry of both the reduced matrix (gjRun A).M and the transformation matrix (gjRun A).E has absolute value at most 1.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTU.M03.TardosLoop
set_option autoImplicit false

theorem CongruencyTU.M03.TardosLoop.gjRun_entries_small {r N : ℕ}
    (A : Matrix (Fin r) (Fin N) ℤ) (ht : A.IsTotallyUnimodular) :
    (∀ i j, |(gjRun A).M i j| ≤ 1) ∧ (∀ i l, |(gjRun A).E i l| ≤ 1) := by sorry
