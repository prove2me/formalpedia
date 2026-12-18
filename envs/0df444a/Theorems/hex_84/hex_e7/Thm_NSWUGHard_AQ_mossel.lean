-- Prove2me | Theorems.hex_84.hex_e7.Thm_NSWUGHard_AQ_mossel
-- name    : NSWUGHard.AQ.mossel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:16:21.542646+00:00
-- url     : https://prove2.me/theorems/84e75cac-1774-539f-adf5-d45c037ebd97
-- title:
--   Mossel's theorem: lower bound for low-influence functions
-- statement:
--   Let $q\ge0$, $k\ge2$, and let $\mu$ be a probability distribution on $\{0,\dots,q\}^k$ that is pairwise uniform (for all distinct coordinates $j_1\neq j_2$ and all $s,t$, the two-dimensional marginal satisfies $\sum_{w:\,w_{j_1}=s,\,w_{j_2}=t}\mu(w)=\frac1{(q+1)^2}$) and satisfies $\mu(w)\ge\alpha>0$ for every $w$. For every $\varepsilon>0$ there are an integer $d\ge1$ and $\tau>0$ (depending only on $q,k,\mu,\alpha,\varepsilon$) such that for every $R$ and every $f:\{0,\dots,q\}^R\to[0,1]$ with $\mathrm{Inf}_i^{\le d}(f)\le\tau$ for all $i\in[R]$,
--
--   $$\mathbb E_{x\sim\mu^{\otimes R}}\Big[\prod_{j=1}^kf(x^j)\Big]\ge\big(\mathbb E f\big)^k-\varepsilon.$$
--
--   This is the lower-bound half of Theorem 2.6 (Mossel) in the case $f_1=\dots=f_k=f$, which is the form used in the soundness analysis of the dictator tests (Theorems 3.4 and A.1).
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), Theorem 2.6, p. 9; Mossel, GAFA 2010, Theorem 6.6

import Mathlib
import Definitions.hex_96.hex_94.Def_NSWUGHard_Influence

noncomputable section
open Classical

namespace NSWUGHard.AQ

/-- Mossel's theorem (lower bound, one function): for a pairwise uniform law `μ` on `[q]_0^k`
bounded below by `α > 0`, low degree-`d` influences force
`E_{μ^{⊗R}}[Π_j f(x^j)] ≥ (E f)^k - ε`. -/
theorem mossel (q k : ℕ) (hk : 2 ≤ k) (μ : (Fin k → Fin (q + 1)) → ℝ) (α : ℝ) (hα : 0 < α)
    (hμα : ∀ w, α ≤ μ w)
    (hμp : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ∀ s t : Fin (q + 1),
      ∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin (q + 1) => w j₁ = s ∧ w j₂ = t), μ w =
        1 / ((q : ℝ) + 1) ^ 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ∃ τ : ℝ, 0 < τ ∧ ∀ (R : ℕ) (f : Cube q R → ℝ),
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ i : Fin R, degInfluence (q := q) f d i ≤ τ) →
      cubeExp (q := q) f ^ k - ε ≤
        ∑ x : Fin k → Fin R → Fin (q + 1), (∏ i : Fin R, μ (fun j => x j i)) * ∏ j : Fin k, f (x j) := by
  sorry

end NSWUGHard.AQ
