-- Prove2me | Theorems.hex_d1.hex_e3.Thm_MoriSovereignty_lyapunov_nonatomic_subset
-- name    : MoriSovereignty.lyapunov_nonatomic_subset
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:27:05.460838+00:00
-- url     : https://prove2.me/theorems/d1e37036-dcdc-50dd-bd66-f9399dc2b09b
-- title:
--   Lyapunov's convexity theorem (subset form) for finitely many nonatomic finite measures
-- statement:
--   **Lyapunov's convexity theorem, subset form.** Let $\mu_1,\dots,\mu_m$ be finitely many finite measures on a measurable space $(S,\Sigma)$, each nonatomic (every measurable set of positive $\mu_k$-measure contains a measurable subset of strictly smaller positive $\mu_k$-measure). Then for every measurable set $A$ and every $t\in[0,1]$ there is a measurable set $B\subseteq A$ with
--
--   $$\mu_k(B)=t\,\mu_k(A)\qquad\text{for all }k=1,\dots,m.$$
--
--   Equivalently, the range $\{(\mu_1(E),\dots,\mu_m(E)):E\in\Sigma\}$ of the vector measure $(\mu_1,\dots,\mu_m)$, and of its restriction to the subsets of any measurable set, is convex. In Mori's paper this is the tool behind the convexity of the ranges $Z$ and $\hat Z$ (Appendix A.7, footnote 24) and, applied repeatedly, behind the Dubins–Spanier partition lemma (Lemma 2).
--
--   **Formalization Note** The measures are indexed by a finite type `κ`; nonatomicity is the platform definition `IsNonatomic`; measures of sets are compared as real numbers via `Measure.real`.
-- source:
--   A. Lyapunov, Sur les fonctions-vecteurs complètement additives, Izv. Akad. Nauk SSSR Ser. Mat. 4 (1940), 465–478; D. A. Ross, An elementary proof of Lyapunov's theorem, Amer. Math. Monthly 112 (2005), 651–653; as used in J. Mori, arXiv:2606.25904v2, Appendix A.7, p. 33, footnote 24 (range of a nonatomic finite-dimensional vector measure is convex)

import Mathlib
import Definitions.hex_67.hex_11.Def_MoriSovereignty_Savage

namespace MoriSovereignty

open MeasureTheory

theorem lyapunov_nonatomic_subset {S : Type*} [MeasurableSpace S] {κ : Type*} [Fintype κ]
    (μ : κ → Measure S) [∀ k, IsFiniteMeasure (μ k)] (hμ : ∀ k, IsNonatomic (μ k))
    (A : Set S) (hA : MeasurableSet A) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ B ⊆ A, MeasurableSet B ∧ ∀ k, (μ k).real B = t * (μ k).real A := by sorry

end MoriSovereignty
