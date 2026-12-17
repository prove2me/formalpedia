-- Prove2me | Theorems.hex_a9.hex_52.Thm_WhitneyEmbedding_local_self_transverse_critical_value_cover
-- name    : WhitneyEmbedding.local_self_transverse_critical_value_cover
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:55:14.346488+00:00
-- url     : https://prove2.me/theorems/a9525a96-cb77-5cad-b40b-942bfb67ed9a
-- title:
--   Local parametric transversality: non-transverse $L$ for two coordinate maps are critical values of maps $\mathcal H\to\mathcal H$
-- statement:
--   Let $V_1,V_2\subseteq\mathbb R^n$ be open, let $g_1,g_2:\mathbb R^n\to\mathbb R^N$ be smooth on $V_1$ and $V_2$ respectively, and let $k\ge 2n$. Put $\mathcal H=\operatorname{Hom}(\mathbb R^N,\mathbb R^k)$.
--
--   Then there are open sets $U_i\subseteq\mathcal H$ and maps $f_i:\mathcal H\to\mathcal H$ of class $C^1$ on $U_i$ ($i\in\mathbb N$) with the following property. Suppose $L\in\mathcal H$, $a\in V_1$ and $b\in V_2$ satisfy
--   $$g_1(a)\neq g_2(b),\qquad L g_1(a)=L g_2(b),\qquad \operatorname{span}\bigl(L(\operatorname{im} dg_1(a))\cup L(\operatorname{im} dg_2(b))\bigr)\neq\mathbb R^k .$$
--   Then $L$ is a critical value of some $f_i$: $L=f_i(z)$ for some $z\in U_i$ with $df_i(z)$ not surjective.
--
--   Classically, where the $m$-th coordinate of $w=g_1(a)-g_2(b)$ is nonzero, the linear maps with $Lw=0$ are parametrized by their other $N-1$ columns. This gives the map
--   $$F_m(a,b,c)=\Psi_{g_1(a)-g_2(b)}(c)$$
--   on a domain of dimension $2n+k(N-1)\le Nk$, which is padded to have domain $\mathcal H$. If the span condition fails, pick $\xi\neq0$ in $(\mathbb R^k)^*$ killing $L\,dg_1(a)$ and $L\,dg_2(b)$. Then the functional $M\mapsto\xi(Mw)$ vanishes on the image of $dF_m$, which follows from differentiating $\Psi_w(c)\,w\equiv0$ in $w$. So $dF_m$ is not surjective.
--
--   This is the Euclidean core of the parametric transversality step in the general-position part of the strong Whitney embedding theorem.
-- source:
--   Coordinate form of the parametric transversality theorem (V. Guillemin and A. Pollack, Differential Topology, Ch. 2 §3; J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., Ch. 6) for the family Phi(a,b,L)=L(g1(a)-g2(b)), as in the general-position step of H. Whitney, Ann. of Math. 45 (1944), pp. 220-246.

import Mathlib
open Function Filter Module Set Topology
open scoped ContDiff

theorem WhitneyEmbedding.local_self_transverse_critical_value_cover (n N : ℕ)
    (g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (V₁ V₂ : Set (EuclideanSpace ℝ (Fin n))) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hg₁ : ContDiffOn ℝ ∞ g₁ V₁) (hg₂ : ContDiffOn ℝ ∞ g₂ V₂)
    (k : ℕ) (hk : 2 * n ≤ k) :
    ∃ (f : ℕ → (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) →
          (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)))
      (U : ℕ → Set (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k))),
      (∀ i, IsOpen (U i)) ∧ (∀ i, ContDiffOn ℝ 1 (f i) (U i)) ∧
      ∀ (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k))
        (a b : EuclideanSpace ℝ (Fin n)),
        a ∈ V₁ → b ∈ V₂ → g₁ a ≠ g₂ b → L (g₁ a) = L (g₂ b) →
        Submodule.span ℝ (L '' Set.range (fderiv ℝ g₁ a) ∪ L '' Set.range (fderiv ℝ g₂ b)) ≠ ⊤ →
        ∃ i, ∃ z ∈ U i, ¬ Surjective (fderiv ℝ (f i) z) ∧ f i z = L := by sorry
