-- Prove2me | Theorems.hex_d2.hex_c0.Thm_ConstGapCircuits_CG_su2_local_gap
-- name    : ConstGapCircuits.CG.su2_local_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:02:55.492147+00:00
-- url     : https://prove2.me/theorems/d2c0a4db-c88a-58a5-b6dc-399a1da925c5
-- title:
--   Local gap $5/4$ for representations of $\mathfrak{su}(2)$
-- statement:
--   Let $A,B,C$ be Hermitian matrices on $\mathbb C^d$ satisfying the $\mathfrak{su}(2)$ relations
--
--   $$[A,B]=2iC,\qquad [B,C]=2iA,\qquad [C,A]=2iB,$$
--
--   (so $A/2,B/2,C/2$ are spin operators), and let $U$ be a unitary with $UAU^\dagger=B$, $UBU^\dagger=C$, $UCU^\dagger=A$. Let $E_A,E_B,E_C$ be the orthogonal projectors onto $\ker A,\ker B,\ker C$. Then $H_0=3-(E_A+E_B+E_C)$ satisfies
--
--   $$H_0^2\succeq\tfrac54\,H_0.$$
--
--   This is the algebraic content of Lemma 3.13 of the source ([HLT25, Corollary 4.2]): in the spin-$\ell$ irreducible representation the kernels are one-dimensional for integer $\ell$ and pairwise overlap with modulus $|P_\ell(0)|$, and the extremal case is $\ell=4$, where the largest eigenvalue of $E_A+E_B+E_C$ off the invariant vectors is $7/4$.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Lemma 3.13, eqs. (3.14)--(3.15)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.su2_local_gap {d : ℕ} (A B C U EA EB EC : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    (hAB : A * B - B * A = (2 * Complex.I) • C) (hBC : B * C - C * B = (2 * Complex.I) • A)
    (hCA : C * A - A * C = (2 * Complex.I) • B)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hUA : U * A * star U = B) (hUB : U * B * star U = C) (hUC : U * C * star U = A)
    (hEA : EA * EA = EA ∧ EA.IsHermitian ∧ ∀ v, Matrix.mulVec EA v = v ↔ Matrix.mulVec A v = 0)
    (hEB : EB * EB = EB ∧ EB.IsHermitian ∧ ∀ v, Matrix.mulVec EB v = v ↔ Matrix.mulVec B v = 0)
    (hEC : EC * EC = EC ∧ EC.IsHermitian ∧ ∀ v, Matrix.mulVec EC v = v ↔ Matrix.mulVec C v = 0) :
    ((3 - (EA + EB + EC)) ^ 2 - ((5 / 4 : ℝ) : ℂ) • (3 - (EA + EB + EC))).PosSemidef := by sorry

end ConstGapCircuits
