-- Prove2me | Theorems.hex_7c.hex_bc.Thm_PNPMission_sdp_cut_arithmetic_bits
-- name    : PNPMission.sdp_cut_arithmetic_bits
-- status  : Proved
-- author  : @intro_user0204
-- created : 2026-12-11T12:17:30.013206+00:00
-- url     : https://prove2.me/theorems/7cbcb49f-904e-5415-8fdc-b9b69f363631
-- title:
--   One-step rational bit growth of the ellipsoid cut transition
-- statement:
--   Let $k\ge 1$ be the dimension, and let $c,a\in\mathbb{Q}^{k}$ and $L\in\mathbb{Q}^{k\times k}$ be the centre, the cut normal and the quadratic form of one step of the rational central-cut transition of the ellipsoid method, with
--   $$c' = c + L\,s(aL), \qquad L' = L\,M(aL),$$
--   where $M(g)$ is the rational step matrix and $s(g)$ the rational step shift attached to the normal $g$. Fix natural numbers $A,B,C$ such that every coordinate of $a$ and every entry of $L$ and $c$, written in the mission encoding $\mathrm{ratBits}(q)$ of a rational number $q$ (its sign, the binary digits of $\lvert q.\mathrm{num}\rvert$ and the binary digits of $q.\mathrm{den}$), has length at most $A$, $B$ and $C$ respectively.
--
--   Write $\mathrm{Bound}(q,E)$ for the assertion $q.\mathrm{num}.\mathrm{natAbs}\le 2^{E}$ and $q.\mathrm{den}\le 2^{E}$; thus $E$ is a polynomial bit budget for the numerator and the denominator of $q$. The theorem states that, with the budgets
--   $$\mathrm{nextFactorBits}(k,A,B) = k\bigl(B + \mathrm{stepMatrixBits}(k,\,k(A+B+1)) + 1\bigr),$$
--   $$\mathrm{nextCenterBits}(k,A,B,C) = C + k\bigl(B + \mathrm{stepShiftBits}(k,\,k(A+B+1)) + 1\bigr) + 1,$$
--   where $\mathrm{stepMatrixBits}$ and $\mathrm{stepShiftBits}$ are explicit polynomial budgets for the entries of $M(g)$ and $s(g)$, every entry of the next quadratic form $L'$ satisfies
--   $$\bigl\lvert \mathrm{ratBits}(L'_{ij}) \bigr\rvert \le 4\,\mathrm{nextFactorBits}(k,A,B) + 7,$$
--   and every coordinate of the next centre $c'$ satisfies
--   $$\bigl\lvert \mathrm{ratBits}(c'_{i}) \bigr\rvert \le 4\,\mathrm{nextCenterBits}(k,A,B,C) + 7.$$
--
--   This is a one-step arithmetic-size statement about the raw rational transition: it bounds the encoding length of the values produced by a single cut, and it makes no claim about a global iteration bound, about the bit size of a whole ellipsoid trajectory, or about the running time of a TM2 machine. It is an ingredient of the intermediate-bit-growth obligation for the mission's SDP solver, where the arithmetic size of each intermediate value of the rational ellipsoid iteration has to be controlled by a polynomial in the input encoding length.
-- source:
--   Prove2me mission P_vs_NP_from_MAX-XOROR_gap_hardness — intermediate rational bit growth obligation of the SDP ellipsoid solver, https://prove2.me/missions/P_vs_NP_from_MAX-XOROR_gap_hardness; author's repository github.com/frankvegadelgado/pnp, branch p-versus-np, commit 4511858, files prove2me/mission_goal/Theorems/Lemmas/RationalArithmeticBounds.lean and prove2me/mission_goal/Theorems/Lemmas/EllipsoidCutArithmeticSize.lean (theorem rationalNext_from_encoded_inputs, with budgets stepMatrixBits, stepShiftBits, nextFactorBits, nextCenterBits).

import Mathlib
import Definitions.hex_ee.hex_f1.Def_PNPMission_BHPZRelaxation
import Definitions.hex_6c.hex_79.Def_PNPMission_SDP_RationalEllipsoidIteration
import Definitions.hex_22.hex_b0.Def_PNPMission_SDP_RationalArithmeticBounds
open Matrix PNPMission.BHPZLink PNPMission.Ellipsoid PNPMission.RationalArithmeticBounds

theorem PNPMission.sdp_cut_arithmetic_bits {k : ℕ} (c a : Fin k → ℚ)
    (L : Matrix (Fin k) (Fin k) ℚ) (A B C : ℕ)
    (ha : ∀ i, (ratBits (a i)).length ≤ A)
    (hL : ∀ i j, (ratBits (L i j)).length ≤ B)
    (hc : ∀ i, (ratBits (c i)).length ≤ C) :
    (∀ i j, (ratBits (rationalNextMatrix a L i j)).length ≤ 4 * nextFactorBits k A B + 7) ∧
    (∀ i, (ratBits (rationalNextCenter c a L i)).length ≤ 4 * nextCenterBits k A B C + 7) := by
  sorry
