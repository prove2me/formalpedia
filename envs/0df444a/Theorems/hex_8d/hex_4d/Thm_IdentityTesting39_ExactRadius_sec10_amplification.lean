-- Prove2me | Theorems.hex_8d.hex_4d.Thm_IdentityTesting39_ExactRadius_sec10_amplification
-- name    : IdentityTesting39.ExactRadius.sec10_amplification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:39:00.624718+00:00
-- url     : https://prove2.me/theorems/8d4db351-d813-436f-8b84-92bbb06f0807
-- title:
--   Confidence amplification of an admissible test by majority vote over blocks
-- statement:
--   For every $\eta>0$ there is a number of blocks $B\ge1$, depending only on $\eta$, with the following property. Let $q$ be a probability vector on a finite label set $\iota$, let $\varepsilon\in\mathbb R$, and let $f:\iota^m\to[0,1]$ be an admissible randomized test on $m$ observations: its rejection probability under $q^{\otimes m}$ is at most $1/3$, and its acceptance probability under $p^{\otimes m}$ is at most $1/3$ for every probability vector $p$ with $\operatorname{TV}(p,q)>\varepsilon$. Then there is a randomized test $F:\iota^{Bm}\to[0,1]$ on $Bm$ observations with
--
--   $$\mathbb E_{q^{\otimes Bm}}F\le\eta,\qquad \mathbb E_{p^{\otimes Bm}}F\ge1-\eta\quad\text{for every probability vector }p\text{ with }\operatorname{TV}(p,q)>\varepsilon.$$
--
--   The test $F$ runs $f$ independently on $B$ consecutive blocks of $m$ observations and rejects when a strict majority of the block decisions reject. This fixed amount of amplification is what converts a prior with constant far mass into a sample-size lower bound.
--
--   **Formalization Note** Expectations under the product law are the finite sums `sampleExpectation`; a randomized majority vote is expressed through the rejection probabilities of the blocks.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §10 second paragraph (printed p.14, PDF p.15): 'Amplify a hypothetical fixed-m test on a fixed number B of independent blocks until both errors are below ρ/10, with B depending only on ρ'; Appendix C.5 (printed p.21): majority voting over B repetitions of a putative 2/3-accurate test

import Definitions.hex_e4.hex_fa.Def_IdentityTesting39_ExactRadius_StatisticalModel

namespace IdentityTesting39.ExactRadius

/-- §10 and Appendix C.5, printed pp.14 and 21 / PDF pp.15 and 22: majority-vote amplification. -/
theorem sec10_amplification (η : ℝ) (hη : 0 < η) :
    ∃ B : ℕ, 0 < B ∧
    ∀ (ι : Type) [Fintype ι] (q : ι → ℝ) (ε : ℝ) (m : ℕ) (f : (Fin m → ι) → ℝ),
      ProbabilityVector q → AdmissibleTest q ε m f →
      ∃ F : (Fin (B*m) → ι) → ℝ, (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) ∧
        sampleExpectation q (B*m) F ≤ η ∧
        ∀ p, ProbabilityVector p → ε < FoundationsRL.GeneralDM.totalVariationDiscrete p q →
          1 - η ≤ sampleExpectation p (B*m) F := by sorry

end IdentityTesting39.ExactRadius
