-- Prove2me | Theorems.hex_9a.hex_6b.Thm_APSCounting893_Main_full_source_output_projection_certificate_any_characteristic
-- name    : APSCounting893.Main.full_source_output_projection_certificate_any_characteristic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T11:07:48.337367+00:00
-- url     : https://prove2.me/theorems/9a6b3837-ca84-5103-8ce6-3de2b32edde4
-- title:
--   A bounded APS-preserving output-projection certificate in arbitrary characteristic
-- statement:
--   Let $K$ be an algebraically closed field of any characteristic. Let $F:K^r\to K^{m+1}$ be polynomial, suppose its Zariski image closure has dimension $r$, and let $d\ge1$ bound all output degrees. There is a nonzero polynomial $q$ in the entries of an $(r+1)\times(m+1)$ matrix with
--   $$
--   \deg q\le(r+1)d^r
--   $$
--   such that every matrix $A$ satisfying $q(A)\ne0$ gives
--   $$
--   \dim\overline{\operatorname{im}(AF)}=r,\qquad
--   0\in\overline{\operatorname{im}F}\iff0\in\overline{\operatorname{im}(AF)}.
--   $$
--   All closures are actual Zariski image closures. This is the full-source-dimension certificate underlying the source's random output reduction. It imposes no separability or characteristic bound.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 3.13 (printed p. 14), in the full-source-dimension setting used by the reduced algorithm; arbitrary-characteristic extension in Remark 6.7 (printed p. 27). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.full_source_output_projection_certificate_any_characteristic
    {K : Type} [Field K] [IsAlgClosed K] {r m : ℕ}
    (F : PolynomialMap K r (m+1))
    (hdim : RSCapacity.algDim (imageClosure F)=((r:ℕ∞):WithBot ℕ∞))
    (d : ℕ) (hd : 0<d) (hdeg : ∀ i,(F i).totalDegree≤d) :
    ∃ q : MvPolynomial (Fin (r+1) × Fin (m+1)) K,
      q≠0 ∧ q.totalDegree≤(r+1)*d^r ∧
      ∀ A : Fin (r+1) × Fin (m+1) → K,MvPolynomial.eval A q≠0 →
        RSCapacity.algDim (imageClosure
          (fun i : Fin (r+1) => ∑ j,MvPolynomial.C (A (i,j))*F j))=((r:ℕ∞):WithBot ℕ∞) ∧
        ((0 : Affine K (m+1))∈imageClosure F ↔
          (0 : Affine K (r+1))∈imageClosure (fun i => ∑ j,MvPolynomial.C (A (i,j))*F j)) := by sorry
