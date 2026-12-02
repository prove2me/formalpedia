-- Prove2me | Theorems.hex_5f.hex_53.Thm_InfoRelaxTS_Gap_remark_5_single_period
-- name    : InfoRelaxTS.Gap.remark_5_single_period
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:00:26.487937+00:00
-- url     : https://prove2.me/theorems/5f53ea3e-895a-5926-b14f-996bbdbc0d2d
-- title:
--   Remark 5: single-period optimality of IRS.FH and IRS.V-Zero
-- statement:
--   This is Remark 5 (single-period optimality) of Min, Maglaras and Moallemi, for IRS.FH and IRS.V-Zero in the conjugate natural-exponential-family setting of Theorem 3.
--
--   Consider $K$ arms with natural-exponential-family rewards whose log-partition functions are $C^2$ with $A_b''\le L$, and a belief $y$ under which every arm's conjugate prior is proper. Let $\bar\mu_b(y_b)$ be the predictive mean reward of arm $b$. When one period remains ($T=1$):
--
--   1. IRS.FH plays only arms that maximize $\bar\mu_b(y_b)$: if it plays $a$ with positive probability, then $\bar\mu_b(y_b)\le\bar\mu_a(y_a)$ for every $b$.
--   2. The same holds for IRS.V-Zero, whatever measurable optimal-allocation selector and argmax tie-break it uses.
--   3. Consequently both policies earn the optimal single-period value:
--   $$
--   V(\pi^{\mathrm{IRS.FH}},1,y)=V(\pi^{\mathrm{IRS.V\text{-}Zero}},1,y)=\max_b\bar\mu_b(y_b).
--   $$
--
--   The reason is that with one period left, the penalized reward of every action equals its predictive mean $\bar\mu_a(y_a)$, so the inner problem is the myopic problem. Together with Proposition 1 this describes how these policies move from Thompson-sampling-like exploration at long horizons to myopic exploitation at the end.
--
--   **Formalization Note** The policies are `fhPol` and `vzPol` of the shared setting file, and $V$ is its outer-loop recursion.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Remark 5, p. 25

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem remark_5_single_period {K : ℕ} [NeZero K] (M : NEFModel K) (L : ℝ)
    (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ)) (sel : (Fin K → ℝ) → Fin K)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (hsel : IsArgmaxSel sel) (hsel_meas : Measurable sel)
    (hasel : IsOptAllocSel asel) (hasel_meas : ∀ T', Measurable (asel T'))
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) :
    (∀ a, fhPol M sel 1 y {a} ≠ 0 → ∀ b, muBar M b (y b) ≤ muBar M a (y a)) ∧
    (∀ a, vzPol M asel sel 1 y {a} ≠ 0 → ∀ b, muBar M b (y b) ≤ muBar M a (y a)) ∧
    V M (fhPol M sel) 1 y = maxArm (fun b => muBar M b (y b)) ∧
    V M (vzPol M asel sel) 1 y = maxArm (fun b => muBar M b (y b)) := by sorry

end InfoRelaxTS.Gap
