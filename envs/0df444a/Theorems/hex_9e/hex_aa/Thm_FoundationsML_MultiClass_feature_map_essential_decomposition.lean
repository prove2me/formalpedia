-- Prove2me | Theorems.hex_9e.hex_aa.Thm_FoundationsML_MultiClass_feature_map_essential_decomposition
-- name    : FoundationsML.MultiClass.feature_map_essential_decomposition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:43:10.716917+00:00
-- url     : https://prove2.me/theorems/9eaad366-d29d-5fd5-8edf-d3ea133a1e72
-- title:
--   Essential separable decomposition of a bounded weakly measurable feature map
-- statement:
--   Let $\mathbb H$ be a real inner product space with completion $\widehat{\mathbb H}$, let $D$ be a probability measure on $X$, and let $\Phi:X\to\mathbb H$ satisfy $\|\Phi(x)\|\le r$ for all $x$, with $x\mapsto\langle w,\Phi(x)\rangle$ measurable for every $w\in\mathbb H$. Then there exist a closed subspace $H_0\subseteq\widehat{\mathbb H}$ with a countable dense subset $Q$, a map $\varphi:X\to H_0$, a measurable $a:X\to[0,\infty)$ and a symmetric relation $\mathrm{Rel}$ on $X$ such that
--
--   1. $x\mapsto\langle u,\varphi(x)\rangle$ is measurable for every $u$, and $\|\varphi(x)\|^2+a(x)^2=r^2$;
--   2. every section $\{x:\mathrm{Rel}(x,y)\}$ is $D$-null;
--   3. for every $w\in\mathbb H$ there is $u\in H_0$ with $\|u\|\le\|w\|$ and $\langle w,\Phi(x)\rangle=\langle u,\varphi(x)\rangle$ for $D$-a.e. $x$, and for every finite family $z_1,\dots,z_n$ of points that are pairwise not related there are reals $c_1,\dots,c_n$ with
--
--   $$
--   \|u\|^2+\sum_{i=1}^n c_i^2\le\|w\|^2,\qquad \langle w,\Phi(z_i)\rangle=\langle u,\varphi(z_i)\rangle+c_i\,a(z_i)\quad(1\le i\le n).
--   $$
--
--   Here $H_0$ is the orthogonal complement of the subspace of directions $w$ with $\langle w,\Phi(x)\rangle=0$ for $D$-a.e. $x$, $\varphi$ is the orthogonal projection of $\Phi$ onto $H_0$, and $\mathrm{Rel}(x,y)$ means that the residual components $\Phi(x)-\varphi(x)$ and $\Phi(y)-\varphi(y)$ are not orthogonal. The decomposition reduces a kernel hypothesis class with an arbitrary, possibly non-separable, feature space (Proposition 9.3, Corollary 9.4) to a separable one plus one fresh orthogonal coordinate per sample point.
--
--   **Formalization Note** $H_0$ is separable because every orthonormal family in it is countable: each unit vector of $H_0$ carries positive $L^2(D)$ mass $\mathbb E\langle b,\Phi(x)\rangle^2$, and these masses sum to at most $r^2$ by Bessel's inequality.
-- source:
--   M. Mohri, A. Rostamizadeh, A. Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Chapter 9, Proposition 9.3 and Corollary 9.4, pp. 219-220 (PDF pp. 236-237): feature mapping Phi: X -> H of a PDS kernel with K(x,x) <= r^2; auxiliary Hilbert-space lemma needed for the formal proof of Corollary 9.4.

import Mathlib

open MeasureTheory

namespace FoundationsML.MultiClass

theorem feature_map_essential_decomposition
    {X Hb : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] (Φ : X → Hb)
    (hΦmeas : ∀ w : Hb, Measurable (fun x => (inner (𝕜 := ℝ) w (Φ x) : ℝ)))
    (r : ℝ) (hr : 0 ≤ r) (hΦr : ∀ x, ‖Φ x‖ ≤ r) :
    ∃ (H0 : Submodule ℝ (UniformSpace.Completion Hb)) (Q : Set (UniformSpace.Completion Hb))
      (φ : X → UniformSpace.Completion Hb) (a : X → ℝ) (Rel : X → X → Prop),
      Q.Countable ∧ Q ⊆ H0 ∧ (H0 : Set (UniformSpace.Completion Hb)) ⊆ closure Q ∧
      (∀ x, φ x ∈ H0) ∧
      (∀ u, Measurable (fun x => (inner (𝕜 := ℝ) u (φ x) : ℝ))) ∧ Measurable a ∧
      (∀ x, 0 ≤ a x ∧ ‖φ x‖ ^ 2 + a x ^ 2 = r ^ 2) ∧
      (∀ x y, Rel x y → Rel y x) ∧ (∀ y, D {x | Rel x y} = 0) ∧
      ∀ w : Hb, ∃ u ∈ H0, ‖u‖ ≤ ‖w‖ ∧
        (∀ᵐ x ∂D, (inner (𝕜 := ℝ) w (Φ x) : ℝ) = inner (𝕜 := ℝ) u (φ x)) ∧
        ∀ (n : ℕ) (z : Fin n → X), (∀ i j, i ≠ j → ¬ Rel (z i) (z j)) →
          ∃ c : Fin n → ℝ, ‖u‖ ^ 2 + ∑ i, c i ^ 2 ≤ ‖w‖ ^ 2 ∧
            ∀ i, (inner (𝕜 := ℝ) w (Φ (z i)) : ℝ) = inner (𝕜 := ℝ) u (φ (z i)) + c i * a (z i) := by
  sorry

end FoundationsML.MultiClass
