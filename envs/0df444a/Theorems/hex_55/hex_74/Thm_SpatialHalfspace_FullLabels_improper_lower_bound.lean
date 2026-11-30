-- Prove2me | Theorems.hex_55.hex_74.Thm_SpatialHalfspace_FullLabels_improper_lower_bound
-- name    : SpatialHalfspace.FullLabels.improper_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:12:27.683123+00:00
-- url     : https://prove2.me/theorems/5574228f-581d-5296-947a-301b24b2d864
-- title:
--   Improper lower bound $\Omega(D^{1+1/p})$ over $\mathcal E(\mu_D)$
-- statement:
--   This is the improper-learning lower bound of Theorem 1.2, equation (4), proved in Appendix D.2 of the source, for both input models.
--
--   Let $p\ge1$, $D\ge2$ and $q=\lfloor D/2\rfloor$ with $q\ge\max\{2^{p+1},30\}$, let $0<\varepsilon\le\varepsilon_*=1/512$ and $\delta\le 1/3$, and fix any $p$-dimensional substrate $G$ for the terminals $U=[q]\times\{0,1\}$. Let $\Pi$ be a learner (whose output may be any measurable classifier) that, for every tuple $P\in\mathcal E(\mu_D)$, is legal and outputs a classifier with excess risk at most $\varepsilon$ with probability at least $1-\delta$. Then
--   $$\sup_{P\in\mathcal E(\mu_D)}\mathrm{BM}_G(\Pi;P)\;\ge\;\frac1{100}\,q^{1+1/p},$$
--   both in the sample model (each terminal sees i.i.d. examples from $P_u$) and in the exact-kernel model (each terminal is given its exact conditional label probabilities).
--
--   Since proper learners are in particular improper learners, the same bound also holds for proper learning; together with the upper bound of Theorem 5.1 it gives the $\Theta(D^{1+1/p})$ rates of Theorem 1.2. The proof uses the family $\tilde P^\sigma$ of Appendix D.1 together with Lemma D.1, a cut-information bound for every ball around the root, the packing bound and radial integration of Lemma 4.2.
-- source:
--   V. Yang, Spatial Communication Complexity of Agnostic Halfspace Learning, STOC 2027 submission #119, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/119.pdf, p. 2 Theorem 1.2 eq. (4); proof in App. D.2, pp. 19-20

import Definitions.hex_ed.hex_02.Def_SpatialHalfspace_FullLabels_Construction

open MeasureTheory ProbabilityTheory UnderstandingML
open scoped ENNReal

namespace SpatialHalfspace.FullLabels

/-- Improper-learning lower bound over `E(μ_D)` (Appendix D.2, both input models). Let
`q = ⌊D/2⌋ ≥ max{2^{p+1}, 30}`, `0 < ε ≤ ε_*` and `δ ≤ 1/3`. On every `p`-dimensional substrate,
every (possibly improper) learner that is legal and reaches excess risk at most `ε` with probability
at least `1 − δ` for every `P ∈ E(μ_D)` has worst-case bit-meter cost at least
`q^{1+1/p}/100`, in the sample model and in the exact-kernel model. -/
theorem improper_lower_bound (p : ℕ) (hp : 1 ≤ p) (D : ℕ)
    (hq1 : (2 : ℝ) ^ (p + 1) ≤ ((D / 2 : ℕ) : ℝ)) (hq2 : (30 : ℝ) ≤ ((D / 2 : ℕ) : ℝ))
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ epsStar) (δ : ℝ) (hδ : δ ≤ 1 / 3)
    (S : Substrate p (Term D)) :
    (∀ Pr : Protocol S (SampleInp D) (Vec D → Bool), Pr.IsLearner false →
      Pr.Achieves sampleModel (env (muD D)) ε (1 - δ) →
      ENNReal.ofReal (1 / 100 * ((D / 2 : ℕ) : ℝ) ^ (1 + 1 / (p : ℝ))) ≤
        Pr.worstBM sampleModel (env (muD D))) ∧
    (∀ Pr : Protocol S (KernelInp D) (Vec D → Bool), Pr.IsLearner false →
      Pr.Achieves kernelModel (env (muD D)) ε (1 - δ) →
      ENNReal.ofReal (1 / 100 * ((D / 2 : ℕ) : ℝ) ^ (1 + 1 / (p : ℝ))) ≤
        Pr.worstBM kernelModel (env (muD D))) := by sorry

end SpatialHalfspace.FullLabels
