-- Prove2me | Theorems.hex_67.hex_bd.Thm_LefebvreVariations_liuzhang_brw_offspring_to_progeny
-- name    : LefebvreVariations.liuzhang_brw_offspring_to_progeny
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:49:05.918306+00:00
-- url     : https://prove2.me/theorems/67bdbf25-1878-4035-bc9d-89ae3d0b7262
-- title:
--   Lefebvre's variations, No. 337 — on a theme by Liu and Zhang: in a subcritical Galton-Watson process an exponential moment of the offspring gives one of the total progeny
-- statement:
--   Consider a Galton–Watson process with offspring law $p$ on $\mathbb N$, started from one ancestor, with subcritical mean $m=\sum_k k\,p_k<1$. Let $\xi$ be the number of offspring of the ancestor and $Z=\sum_{n\ge0}Z_n$ the total progeny, ancestor included. If $\mathbb E\,e^{\theta\xi}<\infty$ for some $\theta>0$, then there is $\delta>0$ with
--   $$
--   \mathbb E\,e^{\delta Z}<\infty .
--   $$
--
--   An exponential moment of the offspring number of a subcritical branching process therefore passes to the total number of descendants, so the total progeny has an exponential tail. This is the non-trivial direction of Theorem C.1 in the appendix of Liu and Zhang's paper on concentration inequalities for branching random walks, where it is used to control the size of the exploration tree in random constraint satisfaction problems. The converse implication, which holds because $\xi\le Z$, is not part of this statement.
--
--   **Formalization Note** The offspring law is `p : PMF ℕ` with mean `∑' k, (k : ENNReal) * p k < 1`; the numbers `ξ n i` are measurable, independent over `(n, i) ∈ ℕ × ℕ`, each with law `p`; `Z 0 = 1` and `Z (n+1) = ∑_{i < Z n} ξ n i`. The ancestor's offspring is `ξ 0 0`. The total progeny `∑_{n≥0} Z n` is not assumed finite: `e^{δ Z}` is the increasing supremum over `N` of `e^{δ (Z 0 + ⋯ + Z (N-1))}` in `[0, ∞]`, and both expectations are lower Lebesgue integrals in `[0, ∞]`, so `< ⊤` is literal finiteness.
--
--   **Why this is a variation.** This varies LiuZhangBRW.Concentration.Supplement.theorem_C_1 on the platform, an open theorem stated as an equivalence (Liu-Zhang, arXiv:1601.04794, Theorem C.1). It is one direction of that iff: an exponential moment of the offspring implies one of the total progeny; the parent also asserts the converse, which is omitted here. The paper proves this direction by a generating-function recursion a_{n+1} = s f(a_n), which I read; the omitted converse is the easy one (xi <= Z), so the direction kept is the substantive half.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   C. Liu and B. Zhang, Concentration Inequalities for Branching Random Walks with Applications to Phase Transitions in CSPs, arXiv:1601.04794 (preprint, not peer-reviewed; title and authors checked on arXiv), Appendix, Theorem C.1; the theorem number is taken from the platform's parent statement and the page number and proof route were not independently verified.

import Mathlib

open MeasureTheory ProbabilityTheory

namespace LefebvreVariations

/-- One direction of Theorem C.1 of Liu and Zhang (arXiv:1601.04794): in a subcritical
Galton–Watson process, an exponential moment of the offspring number of the ancestor implies an
exponential moment of the total progeny `Z = ∑_{n ≥ 0} Z_n` (ancestor included). The reverse
direction is the trivial one (`ξ ≤ Z`) and is not stated here. -/
theorem liuzhang_brw_offspring_to_progeny
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : PMF ℕ) (hsub : ∑' k : ℕ, (k : ENNReal) * p k < 1)
    (ξ : ℕ → ℕ → Ω → ℕ) (hξ_meas : ∀ n i, Measurable (ξ n i))
    (hξ_indep : iIndepFun (fun ni : ℕ × ℕ => ξ ni.1 ni.2) P)
    (hξ_law : ∀ n i k, P (ξ n i ⁻¹' {k}) = p k)
    (Z : ℕ → Ω → ℕ) (hZ0 : ∀ ω, Z 0 ω = 1)
    (hZ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω) :
    (∃ θ : ℝ, 0 < θ ∧
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (ξ 0 0 ω : ℝ))) ∂P < ⊤) →
      (∃ δ : ℝ, 0 < δ ∧
        ∫⁻ ω, (⨆ N : ℕ, ENNReal.ofReal
          (Real.exp (δ * ∑ j ∈ Finset.range N, (Z j ω : ℝ)))) ∂P < ⊤) := by
  sorry

end LefebvreVariations
