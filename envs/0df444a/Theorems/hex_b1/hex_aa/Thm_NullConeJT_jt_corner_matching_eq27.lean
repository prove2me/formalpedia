-- Prove2me | Theorems.hex_b1.hex_aa.Thm_NullConeJT_jt_corner_matching_eq27
-- name    : NullConeJT.jt_corner_matching_eq27
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T06:50:10.559126+00:00
-- url     : https://prove2.me/theorems/b1aae23d-b4d0-518f-87ec-64aef72e7318
-- title:
--   JT gravity §2.1 — The reduced potential and corner matching
-- statement:
--   Pull the bulk JT symplectic potential back to the piecewise slice consisting of a left null ray, a constant-time cap $\Sigma_0$, and a right null ray in an oriented conformal chart. On each piece assume the spin-connection Euler variation vanishes and the indicated derivatives and integrals exist. At the cap joints identify the point, coframe, dilaton, infinitesimal frame rapidity, scalar, and scalar variation. For a specified displacement per unit change of the clock, let $p_{u_*}$ be the integrated potential on that displacement with the scalar and rapidity held fixed. Then the oriented integral is
--
--   $$p_{u_*}\,\delta u_*+\int_{\epsilon}^{1}(\partial_v\varphi_L)\delta\varphi_L\,\mathrm dv+\int_{\epsilon}^{1}(\partial_v\varphi_R)\delta\varphi_R\,\mathrm dv+\int_{\Sigma_0}\pi_\varphi\,\delta\varphi_0\,\mathrm dx+\sum_{i=L,R}\Phi(S_i)\,\delta\Gamma_i.$$
--
--   Here $\pi_\varphi$ is the signed pullback of the scalar Hodge current with the minus sign from Eq. (2.6). The two $\delta\Gamma_i$ include the respective endpoint orientations. Each common function of the matched scalar and boost traces cancels between the oppositely oriented ends of the cap. At a shared corner, invariance under every common boost is equivalent to equality of the dilatons, and at a matched dilaton the charge pairs with the relative boost.
-- source:
--   Venkatesa Chandrasekaran, arXiv:2611.34924v1, §2.1 Eq. (2.7) and §2.2 Figure 5b. https://arxiv.org/html/2611.34924v1#S2.E7

import Definitions.hex_6b.hex_56.Def_NullConeJTCornerMatching

open MeasureTheory Set NullConeJT

theorem NullConeJT.jt_corner_matching_eq27 (L ε a b du : ℝ) (χ : Point → Point) (l c r : JTCornerPiece)
    (leftRegular : JTCornerRegular L χ l ε 1) (capRegular : JTCornerRegular L χ c a b)
    (rightRegular : JTCornerRegular L χ r ε 1)
    (leftNull : ∀ t ∈ uIcc ε 1, (deriv l.path t).2 = -(deriv l.path t).1)
    (rightNull : ∀ t ∈ uIcc ε 1, (deriv r.path t).2 = (deriv r.path t).1)
    (capTime : ∀ t ∈ uIcc a b, (deriv c.path t).1 = 0)
    (joinLeft : jtCapJoint l ε c a) (joinRight : jtCapJoint c b r ε) :
    (jtIntegratedPotential χ du ε a b l c r =
      jtClockMomentum χ ε a b l c r * du +
        (∫ v in ε..1, jtRayMatter l v) + (∫ v in ε..1, jtRayMatter r v) +
        (∫ x in a..b, jtCapMomentum c x * c.matterVariation (c.path x)) +
        jtCornerCharge l 1 * (-l.boost (l.path 1)) + jtCornerCharge r 1 * r.boost (r.path 1)) ∧
    (∀ F : ℝ × ℝ × ℝ × ℝ → ℝ,
      F (jtCornerTrace l ε) - F (jtCornerTrace c a) + F (jtCornerTrace c b) - F (jtCornerTrace r ε) = 0) ∧
    (∀ ΦL ΦR βL βR : ℝ,
      (∀ β : ℝ, ΦR * (βR + β) - ΦL * (βL + β) = ΦR * βR - ΦL * βL) ↔ ΦR = ΦL) ∧
    (∀ Φ βL βR : ℝ, Φ * βR - Φ * βL = Φ * (βR - βL)) := by sorry
