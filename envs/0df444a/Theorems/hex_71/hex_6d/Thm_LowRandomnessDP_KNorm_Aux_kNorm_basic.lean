-- Prove2me | Theorems.hex_71.hex_6d.Thm_LowRandomnessDP_KNorm_Aux_kNorm_basic
-- name    : LowRandomnessDP.KNorm.Aux.kNorm_basic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:09:13.910293+00:00
-- url     : https://prove2.me/theorems/716dd7b0-2c6c-4e52-9ad7-1fd78a13b517
-- title:
--   Basic properties of the $K$-norm of an admissible body
-- statement:
--   Let $d\in\mathbb N$ and let $K\subseteq\mathbb R^d$ be an admissible body: compact, convex, symmetric ($x\in K\iff -x\in K$) and absorbing (every $x$ equals $t z$ for some $t>0$, $z\in K$). Let $\|x\|_K=\inf\{t>0 : x\in tK\}$ be its Minkowski gauge. Then:
--
--   1. $\|x\|_K\ge 0$, $\|x+y\|_K\le\|x\|_K+\|y\|_K$, $\|-x\|_K=\|x\|_K$ and $\|tx\|_K=|t|\,\|x\|_K$ for all $t\in\mathbb R$;
--   2. $\|x\|_K=0$ only for $x=0$, and $x\in K$ if and only if $\|x\|_K\le1$;
--   3. $\|\cdot\|_K$ is continuous, and there are constants $0<c_1,c_2$ with $c_2\|x\|_\infty\le\|x\|_K\le c_1\|x\|_\infty$;
--   4. $\|\cdot\|_K$ is given by a seminorm on $\mathbb R^d$;
--   5. if the Euclidean ball $B_2^d(R)$ ($R>0$) is contained in $K$, then $R\,\|x\|_K\le\|x\|_2$; if $K\subseteq B_2^d(R)$, then $\|x\|_2\le R\,\|x\|_K$.
--
--   These are the facts behind the statement in §2.1 that $\|\cdot\|_K$ is a norm for every absorbing disk not containing a nontrivial subspace, together with the comparison with Euclidean balls used in §3.1.
-- source:
--   Ghentiyala–Kamath–Kumar–Manurangsi, Overcoming the Randomness-Utility Trade-off in Answering Differentially Private Linear Queries, STOC 2027 submission #514, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/514.pdf, §2.1 eq. (1) and footnote 5 (the K-norm of an absorbing disk); properties used throughout §3–4

import Definitions.hex_d6.hex_84.Def_LowRandomnessDP_KNorm_Sampling

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace LowRandomnessDP.KNorm.Aux

theorem kNorm_basic {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) :
    (∀ x, 0 ≤ kNorm K x) ∧
    (∀ x y, kNorm K (x + y) ≤ kNorm K x + kNorm K y) ∧
    (∀ x, kNorm K (-x) = kNorm K x) ∧
    (∀ (t : ℝ) x, kNorm K (t • x) = |t| * kNorm K x) ∧
    (∀ x, kNorm K x = 0 → x = 0) ∧
    (∀ x, x ∈ K ↔ kNorm K x ≤ 1) ∧
    Continuous (kNorm K) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x, kNorm K x ≤ c * ‖x‖) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ kNorm K x) ∧
    (∃ n : Seminorm ℝ (Vec d), ∀ x, n x = kNorm K x) ∧
    (∀ R : ℝ, 0 < R → euclideanBall d R ⊆ K →
      ∀ x, R * kNorm K x ≤ Real.sqrt (∑ j, (x j) ^ 2)) ∧
    (∀ R : ℝ, 0 < R → K ⊆ euclideanBall d R →
      ∀ x, Real.sqrt (∑ j, (x j) ^ 2) ≤ R * kNorm K x) := by sorry

end LowRandomnessDP.KNorm.Aux
