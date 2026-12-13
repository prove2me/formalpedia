-- Prove2me | Theorems.hex_5e.hex_73.Thm_VSPSqrt_lemma_4_2
-- name    : VSPSqrt.lemma_4_2
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:40:44.368251+00:00
-- url     : https://prove2.me/theorems/5e7354bc-72b6-5ad1-8976-6d9ee315d21d
-- title:
--   Lemma 4.2 — flat fluctuation
-- statement:
--   There is an absolute constant $C>0$ such that the following holds for every $n$, every subspace $E\subseteq\mathbb R^n$ with $r_E=\dim E$, every $y\in E$, and all real $p\ge l\ge1$. Let $\varepsilon=\frac12w_E^T(G+iG')w_E-\alpha$ be the flat fluctuation, where $w_E=y+iP_EZ$ and $\alpha=\frac12(y^TG_{EE}y-\operatorname{tr}G_{EE})$. Then
--   $$\Bigl\|\,\|\varepsilon\|_{L^l(Z,G')}\,\Bigr\|_{L^p(G)}\le Cl\bigl(|y|^2+r_E+p\bigr).$$
--   Here $Z\sim\gamma_n$, $G'\sim\mathrm{GOE}(n)$, and $G\sim\mathrm{GOE}(n)$.
--
--   This controls the flat part of the moments $\kappa_l$ in eq. (4.2).
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 4.2, Lemma 4.2, p. 14

import Mathlib
import Definitions.hex_46.hex_06.Def_VSPSqrt_Component

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem lemma_4_2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (E : Submodule ℝ (Vec n)) (y : Vec n), y ∈ E →
      ∀ l p : ℝ, 1 ≤ l → l ≤ p →
        eLpNorm (fun G : Mat n =>
            eLpNorm (fun q : Vec n × Mat n => flatFluct E y q.1 G q.2) (ENNReal.ofReal l)
              ((gaussVec n).prod (goe n)))
          (ENNReal.ofReal p) (goe n) ≤
          ENNReal.ofReal (C * l * (‖y‖ ^ 2 + (Module.finrank ℝ E : ℝ) + p)) := by sorry
end VSPSqrt
