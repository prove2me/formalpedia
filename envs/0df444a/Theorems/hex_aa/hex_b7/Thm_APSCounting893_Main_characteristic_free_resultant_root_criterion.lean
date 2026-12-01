-- Prove2me | Theorems.hex_aa.hex_b7.Thm_APSCounting893_Main_characteristic_free_resultant_root_criterion
-- name    : APSCounting893.Main.characteristic_free_resultant_root_criterion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T18:53:51.277484+00:00
-- url     : https://prove2.me/theorems/aab78f06-b1c7-5bc4-859b-8574544badd0
-- title:
--   The actual integer resultant detects projective roots in every characteristic
-- statement:
--   Let $K$ be any algebraically closed field, of arbitrary characteristic. For positive degrees $d_0,\ldots,d_n$, let $R\in\mathbb Z[\mathbf u]$ be the normalized multivariate resultant, and let $G_0,\ldots,G_n\in K[x_0,\ldots,x_n]$ be homogeneous of the respective degrees. Evaluating the integer coefficients in $K$ and the universal variables at the actual coefficients of $G_i$ gives
--   $$
--   R(G_0,\ldots,G_n)=0
--   \quad\Longleftrightarrow\quad
--   \exists x\in K^{n+1}\setminus\{0\},\quad G_i(x)=0\text{ for every }i.
--   $$
--   There is no lower bound on the characteristic and no separability assumption. The polynomial used is the same normalized integer resultant as in characteristic zero, rather than an assumed characteristic-specific elimination polynomial. This supplies the universal resultant root criterion needed for positive-characteristic APS.
-- source:
--   Michel Demazure, Résultant, discriminant, Enseignement Mathématique 58 (2012), 333–373, §1 Proposition 2, §3 Propositions 3–4, §4 Definition 3 and specialization properties, https://ems.press/content/serial-article-files/44241. Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Definition 4.1. Used in Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Sections 5–6 and Remark 6.7.

import Definitions.hex_a8.hex_7c.Def_ResultantVNP_IsMultivariateResultant
set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main
end APSCounting893.Main

theorem APSCounting893.Main.characteristic_free_resultant_root_criterion {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i,0<d i)
    (R : MvPolynomial (ResultantVNP.CoeffVar d) ℤ)
    (hR : ResultantVNP.IsMultivariateResultant d R)
    (G : Fin (n+1) → MvPolynomial (Fin (n+1)) K)
    (hG : ∀ i,(G i).IsHomogeneous (d i)) :
    MvPolynomial.eval₂ (Int.castRingHom K)
      (fun v : ResultantVNP.CoeffVar d => (G v.1).coeff v.2.1) R=0 ↔
      ∃ x : Fin (n+1) → K,x≠0 ∧ ∀ i,MvPolynomial.eval x (G i)=0 := by sorry
