-- Prove2me | Theorems.hex_d0.hex_91.Thm_InterdepComplexity_equations_6_9
-- name    : InterdepComplexity.equations_6_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:10:50.246192+00:00
-- url     : https://prove2.me/theorems/d091346f-5e93-50c1-8358-c68261f31870
-- title:
--   Eqs. (6)–(9): the interval of $x_1(s)$ cut out by (4b), and $\mathrm{lp}(a)\le\mathrm{rp}(b)\iff f\ge1/\alpha$
-- statement:
--   Equations (6)–(9) of the proof of Lemma 4.15 (value setting), with the indices of (6)–(7) corrected.
--
--   Let $\alpha\ge1$, and let $\rho_1,\rho_2$ be ratios with $0<\rho_i(s)\le1$ for all profiles $s$. Define $\mathrm{lp}(s)=\frac{1/\alpha-\rho_2(s)}{1-\rho_2(s)}$ for $\rho_2(s)\ne1$ and $\mathrm{rp}(s)=\frac{1-1/\alpha}{1-\rho_1(s)}$ for $\rho_1(s)\ne1$. Then:
--
--   1. **(Profile-wise interval, eqs. (6)–(8).)** Suppose $\max(\rho_1(s),\rho_2(s))=1$, which holds for value ratios. Then for every real $x$,
--   $$
--   x\rho_1(s)+(1-x)\rho_2(s)\ge\frac1\alpha \iff \bigl(\rho_2(s)\ne1\Rightarrow \mathrm{lp}(s)\le x\bigr)\ \text{and}\ \bigl(\rho_1(s)\ne1\Rightarrow x\le\mathrm{rp}(s)\bigr).
--   $$
--   2. $\mathrm{lp}(s)\le1$ whenever $\rho_2(s)\ne1$, and $\mathrm{rp}(s)\ge0$ whenever $\rho_1(s)\ne1$.
--   3. **(Eq. (9).)** For profiles $a,b$ with $\rho_2(a)\ne1$ and $\rho_1(b)\ne1$,
--   $$
--   \frac1\alpha\le f\bigl(\rho_2(a),\rho_1(b)\bigr)\iff \mathrm{lp}(a)\le\mathrm{rp}(b),
--   $$
--   where $f(u,v)=\frac{uv-1}{u+v-2}$ is the conflict function. Hence, when there is no $\alpha$-value conflict pair, $\mathrm{lp}(a)\le\mathrm{rp}(b)$ for all $a\prec b$.
--
--   These are the interval facts behind the correctness of the Small-as-Possible algorithm SaP$_v$ (Algorithm 2).
--
--   **Formalization Note.** The paper prints (6) as $\mathrm{lp}=\frac{1/\alpha-\rho_1}{1-\rho_1}$ and (7) as $\mathrm{rp}=\frac{1-1/\alpha}{1-\rho_2}$. Constraint (4b) for $x=x_1$ gives a lower bound only when $\rho_1(s)>\rho_2(s)$ and an upper bound only when $\rho_2(s)>\rho_1(s)$, so the indices must be exchanged. With the printed formulas, (9) would not follow from $f(\rho_2(s),\rho_1(s'))\ge1/\alpha$. The infinite ends ($-\infty$, $+\infty$) are expressed by the implications.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, proof of Lemma 4.15 (value setting), eqs. (6)-(11) and Algorithm 2, pp. 24-26 (PDF 25-27)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents
import Definitions.hex_6b.hex_27.Def_InterdepComplexity_SaP

namespace InterdepComplexity

theorem equations_6_9 {k : ℕ} (α : ℝ) (hα : 1 ≤ α) (ρ : Fin 2 → Profile 2 k → ℝ)
    (hρ : ∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) :
    (∀ s, (ρ 0 s = 1 ∨ ρ 1 s = 1) → ∀ x : ℝ,
      (1 / α ≤ x * ρ 0 s + (1 - x) * ρ 1 s ↔
        (ρ 1 s ≠ 1 → lpV α ρ s ≤ x) ∧ (ρ 0 s ≠ 1 → x ≤ rpV α ρ s))) ∧
    (∀ s, ρ 1 s ≠ 1 → lpV α ρ s ≤ 1) ∧
    (∀ s, ρ 0 s ≠ 1 → 0 ≤ rpV α ρ s) ∧
    (∀ a b, ρ 1 a ≠ 1 → ρ 0 b ≠ 1 →
      (1 / α ≤ conflictF (ρ 1 a) (ρ 0 b) ↔ lpV α ρ a ≤ rpV α ρ b)) := by sorry

end InterdepComplexity
