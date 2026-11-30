-- Prove2me | Theorems.hex_8d.hex_a4.Thm_APSCounting893_Main_direct_affine_section_certificate
-- name    : APSCounting893.Main.direct_affine_section_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T10:04:46.484634+00:00
-- url     : https://prove2.me/theorems/8da4503c-cf33-5786-969f-7cc18794038e
-- title:
--   A low-degree certificate for direct affine input restriction
-- statement:
--   Let $F:\mathbb C^n\to\mathbb C^{m+1}$ be a polynomial map whose image closure has dimension $r$, and put $d=\max(1,\deg f_i)$. Parametrize an affine input restriction directly as
--   $$
--   P_s(u)=A_su+b_s,\qquad A_s\in\mathbb Q^{n\times r},\quad b_s\in\mathbb Q^n.
--   $$
--   There exists a nonzero polynomial $q$ in the $n(r+1)$ coefficients of $(A_s,b_s)$, with
--   $$
--   \deg q\le rd,
--   $$
--   such that every rational coefficient tuple satisfying $q(s)\ne0$ gives
--   $$
--   \overline{(F\circ P_s)(\mathbb C^r)}^{\,\mathrm{Zar}}
--   =
--   \overline{F(\mathbb C^n)}^{\,\mathrm{Zar}}.
--   $$
--   In particular the restriction preserves both image dimension and APS. No nonconstancy assumption on individual outputs is required.
--
--   This is a direct-parametrization variant of the input restriction in Proposition 3.14. Its samples are the affine-map coefficients themselves, whereas the proposition samples equations defining the plane. The certificate allows bounded small integer affine-map coefficients to be used without constructing a rational matrix inverse.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 3.4 and Proposition 3.14, Section 3.3, printed pp. 14–15, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Direct affine-parametrization variant of the generic dominant input-section step.

import Definitions.hex_d5.hex_36.Def_APSCounting893_Main_RandomReduction
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.direct_affine_section_certificate {n m r : ℕ}
    (F : PolynomialMap ℂ n (m+1))
    (hdim : RSCapacity.algDim (imageClosure F)=((r : ℕ∞) : WithBot ℕ∞)) :
    ∃ q : MvPolynomial (Fin n × Fin (r+1)) ℂ,
      q≠0 ∧ q.totalDegree ≤ r*inputDegree F ∧
      ∀ s : Fin n × Fin (r+1) → ℚ,
        MvPolynomial.eval (fun a => (s a : ℂ)) q≠0 →
        imageClosure (fun i => MvPolynomial.eval₂Hom MvPolynomial.C
          (parameterMap ((fun a j => s (a,j.castSucc)),(fun a => s (a,Fin.last r)))) (F i))=
          imageClosure F := by sorry
