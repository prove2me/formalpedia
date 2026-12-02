-- Prove2me | Theorems.hex_84.hex_8b.Thm_APSCounting893_Main_deterministic_full_source_output_projection
-- name    : APSCounting893.Main.deterministic_full_source_output_projection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T11:29:36.395964+00:00
-- url     : https://prove2.me/theorems/848b752d-2f19-59e5-a1c2-305514f91260
-- title:
--   An explicit deterministic APS-preserving projection over one rational-function parameter
-- statement:
--   Let $K$ be any field and let $F=(F_0,\ldots,F_m)$ be polynomials in $r$ variables. Suppose $K[F]$ has Krull dimension $r$, and let $d\ge1$ bound all output degrees. Choose an integer $B>(r+1)d^r$, let $u$ be transcendental over $K$, and define over $E=K(u)$
--   $$
--   G_i(x)=\sum_{j=0}^m u^{B^{(m+2)i+(j+1)}}F_j(x),\qquad 0\le i\le r.
--   $$
--   Then the actual image closure of $G$ over $\overline E$ has dimension $r$, and
--   $$
--   0\in\overline{F(\overline K^{\,r})}^{\mathrm{Zar}}
--   \iff
--   0\in\overline{G(\overline E^{\,r})}^{\mathrm{Zar}}.
--   $$
--   The construction works in every characteristic, including over finite coefficient fields. Its exponents have binary lengths polynomial in the matrix dimensions and $\log B$, giving an explicit projection suitable for succinct circuits.
-- source:
--   Deterministic Kronecker specialization of Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 3.13 (printed p. 14), using Theorem 3.11 (printed p. 13) and Remark 6.7 (printed p. 27). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Mathlib.RingTheory.Localization.FractionRing
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.deterministic_full_source_output_projection
    {K : Type} [Field K] {r m : ℕ} (F : Fin (m+1) → MvPolynomial (Fin r) K)
    (hdim : ringKrullDim (Algebra.adjoin K (Set.range F))=((r:ℕ∞):WithBot ℕ∞))
    (d B : ℕ) (hd : 0<d) (hdeg : ∀ i,(F i).totalDegree≤d)
    (hB : (r+1)*d^r<B) :
    let E := FractionRing (Polynomial K)
    let G : Fin (r+1) → MvPolynomial (Fin r) E := fun i => ∑ j : Fin (m+1),
      MvPolynomial.C ((algebraMap (Polynomial K) E Polynomial.X)^
        (B^(finProdFinEquiv (i,j.succ)).val))*MvPolynomial.map (algebraMap K E) (F j)
    RSCapacity.algDim (imageClosure (fun j => MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (G j)))=
        ((r:ℕ∞):WithBot ℕ∞) ∧
      ((0 : Affine (AlgebraicClosure K) (m+1))∈imageClosure (fun j =>
          MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (F j)) ↔
        (0 : Affine (AlgebraicClosure E) (r+1))∈imageClosure (fun j =>
          MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (G j))) := by sorry
