-- Prove2me | Theorems.hex_ae.hex_89.Thm_APSCounting893_Main_initial_normalized_homotopy_joint_degree
-- name    : APSCounting893.Main.initial_normalized_homotopy_joint_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T01:08:33.550244+00:00
-- url     : https://prove2.me/theorems/ae89bf7b-66d6-5d97-a4ff-fbb9ac02ffa9
-- title:
--   A finite coefficient box for the actual normalized initial homotopy
-- statement:
--   Let $A_j$ be finite rational sets, and let $F_j$ be rational polynomials in $n$ affine variables. Assume
--   $$|A_j|\le d,\qquad \deg F_j\le d$$
--   for every component. Let $G_j$ be the actual initial polynomial
--   $$G_j(X)=\prod_{k\in A_j}\left(k^n+\sum_{l<n}k^lX_l\right).$$
--   For any rational shift $r$, rational scaling matrix $B$ and selected row $i$, form
--   $$Q_i(t,X)=\sum_{j<n}B_{ij}\big((1-t)G_j(X+r)+tF_j(X+r)\big).$$
--   Viewed as one polynomial in the parameter and affine variables, it satisfies
--   $$\deg_{t,X}Q_i\le d+1.$$
--   Every support exponent of this joint polynomial is therefore strictly below $d+2$ in every coordinate.
--
--   This finite box applies to the actual normalized initial homotopy, including the parameter variable. It supplies a valid grid bound for exact coefficient interpolation, independently of the values of the shift and scaling matrix.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.1 and initial forms in Lemma 5.2, printed p. 33 (PDF p. 35); Definition 5.8, printed p. 36 (PDF p. 38); Lemma 5.10 proof, printed p. 37 (PDF p. 39), which bounds the affine degree of the shifted and scaled homotopy before interpolation. The displayed joint-degree bound also counts its degree-one parameter. https://arxiv.org/pdf/2602.17904. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.initial_normalized_homotopy_joint_degree {n : ℕ}
    (A : Fin n → Finset ℚ) (F : Fin n → MvPolynomial (Fin n) ℚ)
    (r : Fin n → ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) (d : ℕ)
    (hA : ∀ j,(A j).card ≤ d) (hF : ∀ j,(F j).totalDegree ≤ d) :
    let H : Fin n → MvPolynomial (Fin n) (Polynomial ℚ):=fun j=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A j))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j)
    let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j))
      (Matrix.of (fun a b=>Polynomial.C (B a b)))
    let P:=MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (fun k : Fin n=>MvPolynomial.X k.succ) (Q i)
    P.totalDegree ≤ d+1 ∧ ∀ e∈P.support,∀ k,e k < d+2 := by sorry
