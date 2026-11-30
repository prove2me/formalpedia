-- Prove2me | Theorems.hex_af.hex_8c.Thm_FoundationsML_MultiClass_levy_distance_triangle_uniform_truncation
-- name    : FoundationsML.MultiClass.levy_distance_triangle_uniform_truncation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:58:36.070663+00:00
-- url     : https://prove2.me/theorems/af8c816c-0d3f-5839-9e46-75aa63e18e9e
-- title:
--   Lévy distance of distribution functions: triangle inequality, $L\le\|F-G\|_\infty$, and truncation at $\pm M$ is a contraction (Koltchinskii–Panchenko, proof of Theorem 7, (4.7))
-- statement:
--   These are the properties of the Lévy distance that Koltchinskii and Panchenko use in the proof of their Theorem 7, on uniform convergence of empirical margin distributions.
--
--   For $F,G:\mathbb R\to\mathbb R$ let
--
--   $$
--   L(F,G)=\inf\{\varepsilon>0:\ F(t)\le G(t+\varepsilon)+\varepsilon\ \text{and}\ G(t)\le F(t+\varepsilon)+\varepsilon\ \ \forall t\}.
--   $$
--
--   Call $F$ a distribution-type function if it is nondecreasing with values in $[0,1]$. For $M\ge0$, the truncation $T_MF$ equals $0$ on $(-\infty,-M)$, equals $F$ on $[-M,M)$, and equals $1$ on $[M,\infty)$. If $F=F_f$ is the distribution function of $f$, then $T_MF_f$ is the distribution function of the clipped function $f_M=(f\wedge M)\vee(-M)$. For distribution-type $F,G,H$:
--
--   1. **(triangle inequality)** $L(F,H)\le L(F,G)+L(G,H)$;
--   2. **(Lévy vs. uniform distance)** if $|F(t)-G(t)|\le p$ for all $t$, then $L(F,G)\le p$;
--   3. **(truncation, (4.7))** $L(T_MF,T_MG)\le L(F,G)$.
--
--   Item 2 yields the bounds $L(F_f,F_{f_M})\le P\{|f|\ge M\}$ and $L(F_{n,f},F_{n,f_M})\le P_n\{|f|\ge M\}$, since $F_f$ and $F_{f_M}$ differ by at most $P\{|f|\ge M\}$ at every point. Combined with item 1, this reduces convergence of $\sup_fL(F_{n,f},F_f)$ to that of the truncated classes. Item 3 is used for the converse implication.
--
--   **Formalization Note** The infimum is `sInf` of the admissible set, which is nonempty ($\varepsilon=1$ is admissible) and bounded below by $0$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 4, definition of the Levy distance (p. 16) and proof of Theorem 7, pp. 18-19: bounds L(F_f, F_{f_M}) <= P{|f| >= M}, the triangle inequality for the Levy distance, and inequality (4.7)

import Mathlib

namespace FoundationsML.MultiClass

theorem levy_distance_triangle_uniform_truncation :
    let Lv : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun F G =>
      sInf {ε : ℝ | 0 < ε ∧ ∀ t, F t ≤ G (t + ε) + ε ∧ G t ≤ F (t + ε) + ε}
    let DF : (ℝ → ℝ) → Prop := fun F => Monotone F ∧ ∀ t, 0 ≤ F t ∧ F t ≤ 1
    let T : ℝ → (ℝ → ℝ) → ℝ → ℝ := fun M F t => if t < -M then 0 else if t < M then F t else 1
    -- triangle inequality
    (∀ F G H, DF F → DF G → DF H → Lv F H ≤ Lv F G + Lv G H) ∧
    -- the Lévy distance is at most the uniform distance
    (∀ F G, DF F → DF G → ∀ p, 0 ≤ p → (∀ t, |F t - G t| ≤ p) → Lv F G ≤ p) ∧
    -- (4.7): truncation at level `M` does not increase the Lévy distance
    (∀ F G, DF F → DF G → ∀ M, 0 ≤ M → Lv (T M F) (T M G) ≤ Lv F G) := by sorry

end FoundationsML.MultiClass
