-- Prove2me | Theorems.hex_a7.hex_73.Thm_FoundationsML_MultiClass_levy_distance_shifted_comparison_bound
-- name    : FoundationsML.MultiClass.levy_distance_shifted_comparison_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:57:29.891396+00:00
-- url     : https://prove2.me/theorems/a773aedc-da3a-524f-8fcc-cf609b8973b8
-- title:
--   Shifted two-sided comparison $F(y)\le G(y+\delta)+\eta$, $G(y)\le F(y+\delta)+\eta$ gives $L(F,G)\le\max(\delta,\eta)$; the choice $\delta=2\sqrt a$ (Koltchinskii–Panchenko, proof of Theorem 10)
-- statement:
--   Koltchinskii and Panchenko measure the distance between the empirical margin distribution $F_{n,f}(y)=P_n\{f\le y\}$ and the true one $F_f(y)=P\{f\le y\}$ by the Lévy distance
--
--   $$
--   L(F,G)=\inf\{\varepsilon>0:\ F(t)\le G(t+\varepsilon)+\varepsilon\ \text{and}\ G(t)\le F(t+\varepsilon)+\varepsilon\ \text{for all }t\in\mathbb R\}.
--   $$
--
--   Let $F,G:\mathbb R\to\mathbb R$ be nondecreasing.
--
--   1. If $\delta>0$, $\eta\ge0$ and for all $y$
--   $$F(y)\le G(y+\delta)+\eta,\qquad G(y)\le F(y+\delta)+\eta,$$
--   then $L(F,G)\le\max(\delta,\eta)$.
--   2. In particular, if $a>0$, $s\ge0$ and these comparisons hold with $\delta=2\sqrt a$ and $\eta=\frac4\delta a+s$, then
--   $$L(F,G)\le2\sqrt a+s .$$
--
--   In the proof of Theorem 10 the comparisons come from sandwiching the indicator $\mathbf 1\{f\le y\}$ between ramp functions of width $\delta$. With probability at least $1-e^{-2t^2}$, the slack is $\eta=\frac4\delta a+\frac t{\sqrt n}$, where $a=\mathbb E\|n^{-1}\sum_i\varepsilon_i\delta_{X_i}\|_{\mathcal F}+Mn^{-1/2}$. Item 2 is then the paper's choice $\delta=2\sqrt a$, which balances the two terms and gives $\sup_fL(F_{n,f},F_f)\le2\sqrt a+t/\sqrt n$.
--
--   **Formalization Note** The Lévy distance is written as `sInf` of the set of admissible $\varepsilon>0$; that set is bounded below by $0$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 4, definition of the Levy distance (p. 16) and proof of Theorem 10, pp. 17-18 (bound (4.3) and the choice delta := 2(E||n^{-1} sum eps_i delta_{X_i}||_F + M n^{-1/2})^{1/2})

import Mathlib

namespace FoundationsML.MultiClass

theorem levy_distance_shifted_comparison_bound (F G : ℝ → ℝ) (hF : Monotone F) (hG : Monotone G) :
    let L : ℝ := sInf {ε : ℝ | 0 < ε ∧ ∀ t, F t ≤ G (t + ε) + ε ∧ G t ≤ F (t + ε) + ε}
    -- shifted two-sided comparison bounds the Lévy distance
    (∀ δ η : ℝ, 0 < δ → 0 ≤ η → (∀ y, F y ≤ G (y + δ) + η ∧ G y ≤ F (y + δ) + η) →
      L ≤ max δ η) ∧
    -- the choice `δ = 2 √a` in the proof of Theorem 10
    (∀ a s : ℝ, 0 < a → 0 ≤ s →
      (∀ y, F y ≤ G (y + 2 * Real.sqrt a) + (4 / (2 * Real.sqrt a) * a + s) ∧
        G y ≤ F (y + 2 * Real.sqrt a) + (4 / (2 * Real.sqrt a) * a + s)) →
      L ≤ 2 * Real.sqrt a + s) := by sorry

end FoundationsML.MultiClass
