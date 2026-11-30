-- Prove2me | Theorems.hex_ce.hex_2d.Thm_QuarticGauss390_EigenBound_momentMatrix_eq_coefMatrix_quartic
-- name    : QuarticGauss390.EigenBound.momentMatrix_eq_coefMatrix_quartic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:04:01.484082+00:00
-- url     : https://prove2.me/theorems/ce2dec42-79c5-510b-80db-fc16848a8f4b
-- title:
--   Moment matrix of a traceless Hermitian operator is a coefficient matrix
-- statement:
--   **Moment matrices of traceless Hermitian operators are coefficient matrices.** Let $Y$ be a Hermitian operator on $\mathcal H=\mathbb C^{2^n}$ with $\operatorname{Tr}Y=0$, and let
--
--   $$R_Y=\sum_{|S|=4}\operatorname{Re}\operatorname{Tr}[Y c_S]\;c_S$$
--
--   be the homogeneous quartic built from its quartic moments. Then the quartic moment matrix of $Y$ (Definition 2.1) equals the coefficient matrix of $R_Y$ (Definition 2.2):
--
--   $$M^{Y}=C^{R_Y}=M^{2^{-n}R_Y}.$$
--
--   This is the identity used in the proof of Lemma 4.3 ("By (2.3), $C^R=D/\Delta$") with $Y=\rho_1-\rho_2$, and it also shows that moment matrices of states lie in an affine space of dimension at most $\binom{2n}{4}$, as used for the Carathéodory bound in Proposition 3.3. It follows from (2.3): diagonal entries are $\operatorname{Tr}Y=0$, entries for pairs sharing one index vanish, and the entry for disjoint pairs records $\mp\operatorname{Re}\operatorname{Tr}[Yc_S]$ with the same sign as in $C^{R}$.
-- source:
--   Parekh, Improved classical optimization of fermionic Hamiltonians beyond Gaussian states, STOC 2027 submission #390, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/390.pdf, p.6 eq. (2.3), p.7 Def. 2.2, used in proof of Lemma 4.3 p.15 and Prop. 3.3 p.13

import Mathlib
import Definitions.hex_e4.hex_8a.Def_QuarticGauss390_EigenBound_CAR
import Definitions.hex_63.hex_13.Def_QuarticGauss390_EigenBound_Moments

open Matrix

namespace QuarticGauss390.EigenBound

theorem momentMatrix_eq_coefMatrix_quartic {n : ℕ} (C : CAR n) (Y : Op n)
    (hY : Y.IsHermitian) (htr : Y.trace = 0) :
    momentMatrix C Y = coefMatrix C (quartic C (fun S => (Y * monomial C S).trace.re)) := by sorry

end QuarticGauss390.EigenBound
