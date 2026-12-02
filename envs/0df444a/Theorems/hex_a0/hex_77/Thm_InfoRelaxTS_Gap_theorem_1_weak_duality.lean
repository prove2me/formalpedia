-- Prove2me | Theorems.hex_a0.hex_77.Thm_InfoRelaxTS_Gap_theorem_1_weak_duality
-- name    : InfoRelaxTS.Gap.theorem_1_weak_duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:05:30.05189+00:00
-- url     : https://prove2.me/theorems/a0771147-4134-589a-ad1d-a7cfda4fb0b0
-- title:
--   Weak duality and monotonicity: $V(\pi)\le W^{\mathrm{IRS.V\text{-}Zero}}\le W^{\mathrm{IRS.FH}}\le W^{\mathrm{TS}}$
-- statement:
--   This is weak duality, Theorem 1, eq. (20), of Min, Maglaras and Moallemi for the three IRS penalties TS, IRS.FH and IRS.V-Zero, combined with the monotonicity of Theorem 2, in the conjugate natural-exponential-family setting of Theorem 3.
--
--   Consider $K$ arms with natural-exponential-family rewards whose log-partition functions are $C^2$ with $A_b''\le L$, and a belief $y$ under which every arm's conjugate prior is proper. Let $\pi$ be any belief-Markov randomized policy: at remaining horizon $n$ and belief $y$ it plays arm $a$ with probability $\pi(n,y)(\{a\})$. These probabilities depend measurably on $y$ and sum to one at proper beliefs. Let $V(\pi,T,y)$ be its expected total reward. Then for every horizon $T$,
--   $$
--   V(\pi,T,y)\;\le\;W^{\mathrm{IRS.V\text{-}Zero}}(T,y)\;\le\;W^{\mathrm{IRS.FH}}(T,y)\;\le\;W^{\mathrm{TS}}(T,y).
--   $$
--
--   The performance bounds of all three information-relaxation penalties are therefore valid upper bounds on the value of every such policy, and hence on the Bayes-optimal value. They are also ordered: the V-Zero penalty gives the tightest of the three.
--
--   **Formalization Note** The policy class is the belief-Markov randomized policies `Policy K` of the shared setting file. The Bayes-optimal policy of the conjugate model belongs to this class, since the belief is a sufficient statistic. The three bounds are `WVZ`, `WFH` and `WTS`.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Theorem 1 eq. (20), p. 11, and Theorem 2 eqs. (57)-(58), p. 25

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem theorem_1_weak_duality {K : ℕ} [NeZero K] (M : NEFModel K) (L : ℝ)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L) (p : Policy K)
    (hpm : ∀ n a, Measurable (fun y => (p n y {a}).toReal))
    (hp1 : ∀ n y, (∀ b, IsProperPrior M b (y b)) → ∑ a, (p n y {a}).toReal = 1)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (T : ℕ) :
    V M p T y ≤ WVZ M T y ∧ WVZ M T y ≤ WFH M T y ∧ WFH M T y ≤ WTS M T y := by sorry

end InfoRelaxTS.Gap
