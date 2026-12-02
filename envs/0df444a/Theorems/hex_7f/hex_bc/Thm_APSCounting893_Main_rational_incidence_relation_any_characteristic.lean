-- Prove2me | Theorems.hex_7f.hex_bc.Thm_APSCounting893_Main_rational_incidence_relation_any_characteristic
-- name    : APSCounting893.Main.rational_incidence_relation_any_characteristic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T10:54:46.596281+00:00
-- url     : https://prove2.me/theorems/7fbcb657-1072-5b87-8698-3eb34dc02b13
-- title:
--   A bounded rational-incidence relation over fields of arbitrary characteristic
-- statement:
--   Let $K$ be any field and let $Q,P_1,\ldots,P_m\in K[x_1,\ldots,x_r]$ have degree at most $d\ge1$, with $Q\ne0$. Put $v_j=P_j/Q$ in the rational function field, and suppose that a selected $r$ of the $v_j$ are algebraically independent over $K$. Introduce independent row variables $A_{ij}$ for $0\le i\le r$ and $1\le j\le m$. Then there is a nonzero polynomial $q$ in an $(r+1)\times(m+1)$ matrix of variables such that
--   $$
--   \deg q\le(r+1)d^r
--   $$
--   and $q$ vanishes under the normalized incidence substitution
--   $$
--   B_{i0}=-\sum_{j=1}^m A_{ij}v_j,\qquad B_{ij}=A_{ij}\ (j\ge1).
--   $$
--   The identity holds in the actual fraction field of the parameter polynomial ring over $K(x)$. No characteristic or separability hypothesis is imposed. This is an algebraic certificate used in the bounded output-projection argument.
-- source:
--   Derived incidence certificate for Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 3.13 (printed p. 14), retaining its degree bound, with Remark 6.7 (printed p. 27). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.AlgebraicIndependent.Basic
set_option autoImplicit false

theorem APSCounting893.Main.rational_incidence_relation_any_characteristic {K : Type} [Field K] {r m : ℕ}
    (Q : MvPolynomial (Fin r) K) (hQ : Q ≠ 0)
    (P : Fin m → MvPolynomial (Fin r) K)
    (v : Fin m → FractionRing (MvPolynomial (Fin r) K))
    (hP : ∀ i, algebraMap _ (FractionRing (MvPolynomial (Fin r) K)) (P i) =
      algebraMap _ (FractionRing (MvPolynomial (Fin r) K)) Q * v i)
    (g : Fin r → Fin m) (hg : AlgebraicIndependent K (v ∘ g))
    (d : ℕ) (hd : 0 < d) (hdQ : Q.totalDegree ≤ d) (hdP : ∀ i, (P i).totalDegree ≤ d) :
    ∃ q : MvPolynomial (Fin (r+1) × Fin (m+1)) K,
      q ≠ 0 ∧ q.totalDegree ≤ (r+1)*d^r ∧ let E := FractionRing (MvPolynomial (Fin r) K)
      let S := MvPolynomial (Fin (r+1) × Fin m) E
      let T := FractionRing S
      MvPolynomial.aeval (R:=K) (S₁:=T) (fun b : Fin (r+1) × Fin (m+1) =>
        Fin.cases (-algebraMap S T (∑ j : Fin m,MvPolynomial.X (b.1,j)*MvPolynomial.C (v j)))
          (fun j => algebraMap S T (MvPolynomial.X (b.1,j))) b.2) q=0 := by sorry
