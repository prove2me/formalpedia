-- Prove2me | Theorems.hex_80.hex_2e.Thm_Chemotaxis_M3Counterexample_directionPolynomialFirstJet_hasDerivAt
-- name    : Chemotaxis.M3Counterexample.directionPolynomialFirstJet_hasDerivAt
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:58:10.465626+00:00
-- url     : https://prove2.me/theorems/802e49a6-9f45-5e16-85a0-5d074c554c01
-- title:
--   Conditional differentiation of the first variation of the direction polynomial
-- statement:
--   Let $X$ be the product of the first cosine mode complement in the mean-zero real-even weighted Wiener space of order two and the real scalar space for the sensitivity. Let $q$ and $p$ be maps from $\mathbb R$ to $X$, let $r\in X$, and let $a\in\mathbb R$ be the reference point. Assume $q$ is differentiable at $a$ with derivative $p(a)$ and $p$ is differentiable at $a$ with derivative $r$. Write $s_0(t)$ and $s_1(t)$ for the scalar components of $q(t)$ and $p(t)$ and $s_2$ for the scalar component of $r$. Along the curve, write $D_0$ for the denominator factor and $F_0$ for the flux factor of the direction polynomial. Write $D_1,F_1$ for their first variation expressions formed from $t,q(t),p(t)$ and $D_2,F_2$ for their second variation expressions formed at $a$ using $q(a),p(a),r$. Let $P$ denote the spatial derivative of the direction profile along $q$ and let $L$ be the linear map that gives its variation from an increment in $X$. The first variation is $J(t)=D_1(t)P(t)+D_0(t)Lp(t)-s_1(t)F_0(t)-s_0(t)F_1(t)$. Under the stated differentiability assumptions, its derivative exists in the weighted Wiener algebra of order one and is
--
--   $$
--   J'(a)=D_2P+2D_1Lp+D_0Lr-s_2F_0-2s_1F_1-s_0F_2,
--   $$
--
--   where all time-dependent quantities on the right are evaluated at $a$, products of Wiener elements are algebra products, and multiplication by the sensitivity components is real scalar multiplication.
--
--   The identity identifies the derivative at the reference point of the first variation with the second variation expression, retaining both mixed product terms.
-- source:
--   Chemotaxis/Paper3/MinimalSteadyWADirection.lean, lines 1184-1349, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_64.hex_50.Def_Chemotaxis_Paper3_MinimalSteadyWADirection
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.M3Counterexample
open Chemotaxis.Wiener
open scoped Topology

theorem Chemotaxis.M3Counterexample.directionPolynomialFirstJet_hasDerivAt
    {q qdot : ℝ → BranchImplicit} {qddot : BranchImplicit} {a : ℝ}
    (hq : HasDerivAt q (qdot a) a)
    (hqdot : HasDerivAt qdot qddot a) :
    HasDerivAt
      (fun t : ℝ =>
        directionPolynomialFirstJet t (q t) (qdot t))
      (directionPolynomialSecondJet a (q a) (qdot a) qddot) a := by sorry
