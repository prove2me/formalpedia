-- Prove2me | Theorems.hex_d6.hex_54.Thm_GaussLocalMaxColoring_Main_lemma_40_case2_lower
-- name    : GaussLocalMaxColoring.Main.lemma_40_case2_lower
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-04T15:13:46.73129+00:00
-- url     : https://prove2.me/theorems/d654b773-6ebe-5516-a33c-d931296734a7
-- title:
--   Lemma 40, Case 2 for 1.968 ≤ A ≤ 2.15 — computer-verified parameters at ρ = −1/2
-- statement:
--   Let $1.968\le A\le 2.15$ and $\rho=-\tfrac12$ (Case 2 of Lemma 40). Put $L=A$, $J=D_a+\tfrac14$, $\Lambda=3999/1000$.
--
--   **Statement.** There exist $(a,b,\mu,c,\kappa,\theta)$, independent of $\rho'$, such that (i) $a,\mu,c,\kappa\ge0$, $b\in\mathbb R$, $0<\theta<14$; (ii) $a^2+b^2+\mu^2\le1-10^{-12}$ and $c^2+\kappa^2\le\tfrac14-10^{-20}$; (iii) $L^2+\Lambda(\mu+\theta(\mu+\kappa))^2\ge J+10^{-18}$; (iv) for every $\rho'$ with $-\tfrac12\le\rho'\le\tfrac12-\rho$ and $\tfrac34-\rho^2-\rho'^2-\rho\rho'\ge0$,
--   $$\frac{L(1/2+\rho\rho')-(1+\theta)b(\rho'+\rho/2)+\theta c|\rho'+\rho/2|}{\sqrt{1-\rho^2}}+\tfrac32(1+\theta)a-\tfrac{\sqrt3}2\theta A\ge q_A(\rho')+3\cdot10^{-6}.$$
--   The paper verifies this by computation (Appendix C).
--
--   **Formalization Note.** This is one of three parts into which Lemma 40 (`GaussLocalMaxColoring.Main.lemma_40`) is split so that pieces of the computer-assisted proof can be registered as they are completed: Case 1; Case 2 for $2.15\le A\le A_0$; Case 2 for $1.968\le A\le2.15$. The three parts together imply Lemma 40 as published (checked in Lean). The definitions `L40Conds`, `L40Case1`, `L40Case2`, $q_A$, $q_c$, $A_0$ are those of the mission, unchanged. The threshold $2.15$ is the one of Lemma 61: for $A\ge2.15$ one has $q_A=q_c$ on $[-\tfrac12,1]$.
--
--   Differences from the source:
--   - scope: Lemma 40 (both cases, all $1.968\le A\le A_0$) → one case, respectively one range of $A$; reason: a split of the same statement, requested for the computer-assisted proof; nothing is weakened, since the parts together give the lemma
-- source:
--   Deguchi, Kawarabayashi, Yoneda, Yoneda (2026), An O(n^0.1537)-Coloring Algorithm for 3-Colorable Graphs, arXiv:2610.35859 (SHA-256 9917b0a1…), Lemma 40, printed p. 42 (PDF 44); Appendix C (pp. 72–77, PDF 74–79)

import Mathlib
import Definitions.hex_e7.hex_a3.Def_GaussLocalMaxColoring_Main_Section5
open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
open RecGaussColoring.Main
open Classical

namespace GaussLocalMaxColoring.Main

/-- **Lemma 40, Case 2, for `1.968 ≤ A ≤ 2.15`** (p. 42, PDF 44; verified by computation in
Appendix C). At `ρ = −1/2`, with the entries `L = A`, `J = D_a + 1/4`, `Λ = 3999/1000`, there exist
`(a, b, μ, c, κ, θ)`, independent of `ρ′`, satisfying (i)–(iv). -/
theorem lemma_40_case2_lower (A : ℝ) (hA1 : 1968 / 1000 ≤ A) (hA2 : A ≤ 215 / 100) :
    ∃ a b μ c κ θ : ℝ, L40Case2 A a b μ c κ θ := by sorry

end GaussLocalMaxColoring.Main
