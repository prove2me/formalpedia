-- Prove2me | Theorems.hex_ac.hex_f6.Thm_FoundationsRL_E2DStructured_dec_le_decHull_of_finite_class
-- name    : FoundationsRL.E2DStructured.dec_le_decHull_of_finite_class
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:24:36.014488+00:00
-- url     : https://prove2.me/theorems/acf69e6e-e74c-42e0-8823-f07e8c62c993
-- title:
--   For a finite class of bounded functions, no reference model exceeds $\mathrm{dec}_\gamma(\mathcal F)$
-- statement:
--   Let $\Pi$ be a measurable decision space and $\mathcal F$ a nonempty finite class of bounded measurable functions $\Pi\to\mathbb R$, each attaining its maximum. Let $\gamma>0$ and let $\hat f:\Pi\to\mathbb R$ be any measurable reference model. Then
--   $$\mathrm{dec}_\gamma(\mathcal F,\hat f)\le\mathrm{dec}_\gamma(\mathcal F)=\sup_{\bar f\in\mathrm{co}(\mathcal F)}\mathrm{dec}_\gamma(\mathcal F,\bar f),$$
--   where $\mathrm{dec}_\gamma(\mathcal F,\hat f)=\inf_{p\in\Delta(\Pi)}\sup_{f\in\mathcal F}\mathbb E_{\pi\sim p}\big[f(\pi_f)-f(\pi)-\gamma(f(\pi)-\hat f(\pi))^2\big]$.
--
--   This is the inequality "$\le$" of Proposition 24 for a finite class $\mathcal F$: reference models outside the convex hull of $\mathcal F$ do not increase the Decision-Estimation Coefficient. Here $\Pi$ is arbitrary (possibly infinite), and the compact player of the minimax theorem is the simplex $\Delta(\mathcal F)$.
--
--   **Formalization Note.** Expectations are `lintegral`s combined in `EReal` as in `decObjective`; $\mathrm{co}(\mathcal F)$ is `convexHull ℝ F`.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §4.6, Proposition 24, p. 80, and Exercise 10, p. 80 (inequality (4.31) and Lemma 41), case of a finite class

import Mathlib
import Definitions.hex_d1.hex_c9.Def_FoundationsRL_E2DStructured_IsRewardClass
import Definitions.hex_b8.hex_e7.Def_FoundationsRL_E2DStructured_decHull

open MeasureTheory
open scoped ENNReal

namespace FoundationsRL.E2DStructured

theorem dec_le_decHull_of_finite_class {D : Type*} [MeasurableSpace D] (F : Set (D → ℝ))
    (hF : IsRewardClass F) (hne : F.Nonempty) (hfinF : F.Finite)
    (hbdd : ∀ f ∈ F, ∃ C : ℝ, ∀ π, |f π| ≤ C)
    (γ : ℝ) (hγ : 0 < γ) (fhat : D → ℝ) (hfhat : Measurable fhat) :
    dec γ F fhat ≤ decHull γ F := by sorry

end FoundationsRL.E2DStructured
