-- Prove2me | Theorems.hex_6a.hex_d7.Thm_APSCounting893_Main_algebraic_laurent_projective_limits_finite
-- name    : APSCounting893.Main.algebraic_laurent_projective_limits_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:12:49.261119+00:00
-- url     : https://prove2.me/theorems/6ad7882c-28fe-54d8-9512-2af22529baa9
-- title:
--   Finiteness of actual algebraic Laurent projective specializations
-- statement:
--   Fix a field $K$ and the specified valuation and residue data on $E=\overline{K((t))}$. Let $G_1,\ldots,G_m$ be homogeneous forms over $E$ in $n+1$ projective coordinates. Suppose that their only common zero with zeroth coordinate zero is the zero vector, and that their actual affine zero set in the chart $x_0=1$ is the finite set $S$.
--
--   Then the set
--   $$
--   \left\{[\operatorname{res}(q_0):\cdots:\operatorname{res}(q_n)]:\ q\in\mathcal O_E^{n+1},\ G_i(q)=0\ \text{for all }i,\ \operatorname{res}(q_j)\ne0\ \text{for some }j\right\}
--   $$
--   is finite. Projective classes are represented by the canonical representative obtained by dividing by the first nonzero coordinate.
--
--   This retains all projective specializations, including those whose zeroth residue coordinate vanishes. The no-infinity hypothesis concerns the generic system over $E$, and places no such restriction on its residues. The statement holds in every characteristic.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Definition 4.5 and the finiteness assertion of Lemma 4.6, printed p. 25 (PDF p. 27), https://arxiv.org/abs/2602.17904. Supporting projective specialization step in Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Section 5, Lemma 5.2 and equation (5.4), printed p. 21, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This isolates finiteness of the actual projective residue set from a finite generic affine fiber with no generic roots at infinity.

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.algebraic_laurent_projective_limits_finite
    (K : Type) [Field K] (D : LaurentValuationData K)
    (n m : ℕ) (d : Fin m → ℕ)
    (G : Fin m → MvPolynomial (Fin (n+1)) (AlgebraicLaurentField K))
    (hG : ∀ i, (G i).IsHomogeneous (d i))
    (hnoInf : ∀ q : Fin (n+1) → AlgebraicLaurentField K, q 0 = 0 →
      (∀ i, MvPolynomial.eval q (G i) = 0) → q = 0)
    (S : Finset (Fin n → AlgebraicLaurentField K))
    (hS : (S : Set _) = {x | ∀ i, MvPolynomial.eval (Fin.cons 1 x) (G i) = 0}) :
    {z : Fin (n+1) → K | ∃ q : Fin (n+1) → D.ring,
      (∃ j, D.residue (q j) ≠ 0) ∧
      (∀ i, MvPolynomial.eval (fun j => (q j).val) (G i) = 0) ∧
      z = projectiveRepresentative (fun j => D.residue (q j))}.Finite := by sorry
