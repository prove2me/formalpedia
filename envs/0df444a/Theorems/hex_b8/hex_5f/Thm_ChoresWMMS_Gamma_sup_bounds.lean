-- Prove2me | Theorems.hex_b8.hex_5f.Thm_ChoresWMMS_Gamma_sup_bounds
-- name    : ChoresWMMS.Gamma_sup_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:50:40.574963+00:00
-- url     : https://prove2.me/theorems/b85f99c3-9c72-56b7-bd37-7cc297f81345
-- title:
--   $e\le\Gamma=\sup_I\gamma(I)<4.124234528$
-- statement:
--   The optimal universal existence factor $\Gamma=\sup_I\gamma(I)$ lies in $[e,\,4.124234528)$.
--
--   For a finite chore instance $I$ (positive weights, nonnegative additive costs) whose agents all have positive weighted maximin shares $\mu_i>0$, let
--   $$
--   \gamma(I)=\min_{(A_1,\dots,A_n)}\max_i\frac{v_i(A_i)}{\mu_i}=\inf\{\beta:\ I\text{ admits a }\beta\text{-WMMS allocation}\},
--   $$
--   and let $\Gamma=\sup_I\gamma(I)$, the supremum over all such instances. Then
--   $$
--   e\;\le\;\Gamma\;<\;4.124234528 .
--   $$
--
--   This is the quantity $\Gamma$ defined at the start of Section 5 of Nguyen, Elbassioni and Rothe, "the optimal universal existence factor, rather than an approximation ratio relative to the best allocation of a fixed instance". The lower bound is Theorem 5.1 and the upper bound comes from Theorem 4.2 with Lemma 4.1.
--
--   **Formalization Note** Instances range over `Instance (Fin n) (Fin m)` with $n\ge1$, satisfying `Valid` and $\mathrm{WMMS}_i>0$ for all $i$; $\gamma(I)$ is written as `sInf` of the feasible factors, which equals the min–max ratio by `ChoresWMMS.gamma_eq_min_max`, and $\Gamma$ is `sSup`.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 5, p. 10-11: 'For a problem instance I with positive weighted maximin shares, define γ(I) = min max v_i(A_i)/µ_i, Γ = sup_I γ(I). Basically, Γ is the optimal universal existence factor'; Theorem 5.1 (lower bound e) and Theorem 4.2 / Lemma 4.1 (α⋆ < 4.124234528)

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ChoresWMMS

theorem Gamma_sup_bounds :
    Real.exp 1 ≤ sSup {γ : ℝ | ∃ (n m : ℕ) (_ : NeZero n) (I : Instance (Fin n) (Fin m)),
        I.Valid ∧ (∀ i, 0 < WMMS I i) ∧
        γ = sInf {β : ℝ | ∃ A : Fin m → Fin n, IsApproxWMMS I β A}} ∧
    sSup {γ : ℝ | ∃ (n m : ℕ) (_ : NeZero n) (I : Instance (Fin n) (Fin m)),
        I.Valid ∧ (∀ i, 0 < WMMS I i) ∧
        γ = sInf {β : ℝ | ∃ A : Fin m → Fin n, IsApproxWMMS I β A}} < 4.124234528 := by sorry

end ChoresWMMS
