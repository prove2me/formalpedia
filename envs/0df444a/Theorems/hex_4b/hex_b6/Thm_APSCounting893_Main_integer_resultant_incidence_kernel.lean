-- Prove2me | Theorems.hex_4b.hex_b6.Thm_APSCounting893_Main_integer_resultant_incidence_kernel
-- name    : APSCounting893.Main.integer_resultant_incidence_kernel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T18:48:39.20552+00:00
-- url     : https://prove2.me/theorems/4bb65ecd-ee5c-5286-8db5-a35217bedcee
-- title:
--   The normalized integer resultant generates the incidence-chart kernel
-- statement:
--   Let $d_0,\ldots,d_n$ be positive degrees, and let $R$ be the normalized integer multivariate resultant, characterized by its complex common-root criterion, diagonal normalization, and complex irreducibility. On the affine incidence chart $x_0=1$, solve each homogeneous equation for the coefficient of $x_0^{d_i}$. Let $\Phi$ send the universal coefficients to these chart expressions. Then
--   $$
--   \ker(\Phi:\mathbb Z[\mathbf u]\longrightarrow\mathbb Z[\mathbf v,x_1,\ldots,x_n])=(R).
--   $$
--   This integral kernel identity supports specialization arguments without requiring the coefficient field to be flat over the integers.
-- source:
--   Michel Demazure, Résultant, discriminant, Enseignement Mathématique 58 (2012), 333–373, §3 Propositions 3–4 and §4 Definition 3, https://ems.press/content/serial-article-files/44241. The incidence elimination equation and its normalization; used for the characteristic-free resultant of Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Definition 4.1, and Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Sections 5–6 and Remark 6.7.

import Definitions.hex_8d.hex_de.Def_APSCounting893_Main_ResultantIncidenceData
import Definitions.hex_a8.hex_7c.Def_ResultantVNP_IsMultivariateResultant
set_option autoImplicit false

theorem APSCounting893.Main.integer_resultant_incidence_kernel {n : ℕ}
    (d : Fin (n+1) → ℕ) (hd : ∀ i,0<d i)
    (R : MvPolynomial (ResultantVNP.CoeffVar d) ℤ)
    (hR : ResultantVNP.IsMultivariateResultant d R) :
    RingHom.ker (ResultantIncidence.resultantChartHom (K:=ℤ) d).toRingHom=Ideal.span {R} := by sorry
