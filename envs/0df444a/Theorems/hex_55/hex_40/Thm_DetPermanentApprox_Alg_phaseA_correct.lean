-- Prove2me | Theorems.hex_55.hex_40.Thm_DetPermanentApprox_Alg_phaseA_correct
-- name    : DetPermanentApprox.Alg.phaseA_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:34:42.384797+00:00
-- url     : https://prove2.me/theorems/5540658c-7d8a-42c0-a9bf-fb8ec9c4fe2b
-- title:
--   Correctness of the scaling and rounding phase
-- statement:
--   Let $A$ be an $n\times n$ matrix with nonnegative real entries and let $s\in\mathbb N$. Run phase A (`scaling`, `scaleMatrix`, `roundUp`) on $A$, and let $p=\lceil\log_2(n\cdot n!)\rceil+s$.
--
--   1. If the assignment phase fails (`scaling A = none`), then $\operatorname{per}A=0$.
--   2. Otherwise, with row and column scalings $X,Y$, scaled matrix $B_{ij}=A_{ij}X_iY_j$ and rounded matrix $C$:
--      - all $X_i$ and $Y_j$ are positive, and
--      $$\operatorname{per}B=\Big(\prod_iX_i\Big)\Big(\prod_jY_j\Big)\operatorname{per}A;$$
--      - $C$ is admissible rounded data with precision $p$ (entries in $[0,1]$ on the grid $2^{-p}\mathbb Z$, $\operatorname{per}C\ge1$, total support), and every entry of $C$ is positive;
--      - the rounding error is controlled:
--      $$\operatorname{per}B\le\operatorname{per}C\le\big(1+2^{-s}\big)\operatorname{per}B.$$
--
--   This is the strongly polynomial preprocessing step (the role of Lemma 4.1): it reduces the approximation of $\operatorname{per}A$ to that of a matrix with entries in $[2^{-p},1]$ whose permanent is between $1$ and $n!$ up to the factor $1+2^{-s}$.
-- source:
--   Dong–Jain, A deterministic (1+ε)^n approximation for the permanent of a nonnegative matrix (STOC 2027 #704), Section 4, Lemma 4.1 (scaling/rounding guarantees), for the successive-shortest-path implementation DetPermanentApprox_Alg_Scale

import Mathlib
import Definitions.hex_1d.hex_8c.Def_DetPermanentApprox_Alg_Scale
open DetPermanentApprox.Main
open scoped BigOperators

namespace DetPermanentApprox.Alg
theorem phaseA_correct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (s : ℕ) :
    (scaling A = none → A.permanent = 0) ∧
      ∀ X Y, scaling A = some (X, Y) →
        (∀ i, 0 < X i) ∧ (∀ j, 0 < Y j) ∧
        (scaleMatrix A X Y).permanent = (∏ i, X i) * (∏ j, Y j) * A.permanent ∧
        RoundedData (roundUp (scaleMatrix A X Y) (precision n s)) (precision n s) ∧
        (∀ i j, 0 < roundUp (scaleMatrix A X Y) (precision n s) i j) ∧
        (scaleMatrix A X Y).permanent ≤
          (realMatrix (roundUp (scaleMatrix A X Y) (precision n s))).permanent ∧
        (realMatrix (roundUp (scaleMatrix A X Y) (precision n s))).permanent ≤
          (1 + (alpha s : ℝ)) * (scaleMatrix A X Y).permanent := by sorry
end DetPermanentApprox.Alg
