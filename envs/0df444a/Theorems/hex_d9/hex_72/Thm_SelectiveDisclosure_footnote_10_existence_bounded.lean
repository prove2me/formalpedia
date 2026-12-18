-- Prove2me | Theorems.hex_d9.hex_72.Thm_SelectiveDisclosure_footnote_10_existence_bounded
-- name    : SelectiveDisclosure.footnote_10_existence_bounded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:28:38.181972+00:00
-- url     : https://prove2.me/theorems/d97272c6-80fa-5f0c-9625-4a25cfb89568
-- title:
--   Footnote 10(a), bounded-support case
-- statement:
--   This is the case of footnote 10 (existence half) where the type distribution has bounded support, with largest type at least $1$.
--
--   Let $(\Theta,A,\pi_0,u^s,u^r)$ satisfy Assumption 1, and let $\sigma^*$ be the unique optimal experiment. Write $\underline u(\pi)=\min_{a\in A^*(\pi)}u^s(a)$ and $\bar u(\pi)=\max_{a\in A^*(\pi)}u^s(a)$. Suppose every belief $\pi$ induced by $\sigma^*$ is **strongly credible**:
--
--   $$
--   \bar u(\pi)\;\ge\;\underline u(\pi')\qquad\text{for every }\pi'\in\Delta(\Theta)\text{ with }\mathrm{supp}(\pi')\subseteq\mathrm{supp}(\pi).
--   $$
--
--   Let $p\in\Delta(\mathbb N)$ be a type distribution and $N\ge 1$ an integer such that
--
--   1. $p(N)>0$, and
--   2. $p(t)=0$ for every $t>N$ (so $N$ is the largest type in the support of $p$).
--
--   No assumption is made on $p(0)$. Then there is a PEBE $(\sigma^s,\alpha,\nu)$ of the selective-disclosure game with type distribution $p$ in which the sender's ex ante payoff equals the commitment payoff $\bar V(\pi_0)$.
--
--   Together with the unbounded-support cases and the degenerate case $p=\delta_0$, this completes the existence statement of footnote 10. The equilibrium has the sender run $\sigma^*$ and stop. After a deviation to another initial experiment, the sender reveals the state with a fully revealing experiment and conceals it with a state-dependent probability; the receiver's beliefs off the path are pinned by a lexicographic conditional probability system in which, once $N$ experiments have been run, no further deviation is possible.
--
--   **Formalization Note.** The bound $N\ge1$ excludes $p=\delta_0$, which is handled separately. The case $p(0)=0$ is allowed; there the off-path beliefs after a first deviation are placed on a single state, chosen to minimize the sender's payoff.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, footnote 10, Section 3.2, p. 10 (PDF 11); construction of the proof of Theorem 1, Appendix D

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief

open MeasureTheory

namespace SelectiveDisclosure

theorem footnote_10_existence_bounded {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    [Nonempty A] (E : Environment Θ A) (hA1 : E.Assumption1)
    (σstar : ProbabilityMeasure (Belief Θ)) (hA2 : E.IsUniqueOptimal σstar)
    (hSC : ∀ π : Belief Θ, Induces σstar π → E.StronglyCredible (π : Θ → ℝ))
    (p : PMF ℕ) (N : ℕ) (hN : 1 ≤ N) (hpN : p N ≠ 0) (hmax : ∀ t, N < t → p t = 0) :
    ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
      IsPEBE E p σs α ν ∧ senderPayoff E p σs α = E.Vbar := by sorry

end SelectiveDisclosure
