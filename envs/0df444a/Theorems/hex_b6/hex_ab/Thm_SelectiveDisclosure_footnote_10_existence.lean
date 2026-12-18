-- Prove2me | Theorems.hex_b6.hex_ab.Thm_SelectiveDisclosure_footnote_10_existence
-- name    : SelectiveDisclosure.footnote_10_existence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:33:46.877272+00:00
-- url     : https://prove2.me/theorems/b6ab3292-22ae-5fd4-ba77-322a8a01a733
-- title:
--   Footnote 10(a): strong credibility gives a PEBE attaining $\bar V(\pi_0)$
-- statement:
--   Let $(\Theta,A,\pi_0,u^s,u^r)$ satisfy Assumption 1, and let $\sigma^*$ be the unique optimal experiment. Write $\underline u(\pi)=\min_{a\in A^*(\pi)}u^s(a)$. Suppose every belief $\pi$ induced by $\sigma^*$ is **strongly credible**:
--
--   $$
--   \bar u(\pi)\;\ge\;\underline u(\pi')\qquad\text{for every }\pi'\in\Delta(\Theta)\text{ with }\mathrm{supp}(\pi')\subseteq\mathrm{supp}(\pi).
--   $$
--
--   Then for every type distribution $p\in\Delta(\mathbb N)$ there is a PEBE $(\sigma^s,\alpha,\nu)$ in which the sender's ex ante payoff equals the commitment payoff $\bar V(\pi_0)$.
--
--   This is the existence half of footnote 10 of the source. It extends the first statement of Theorem 1, which concerns monotone environments, to non-monotone ones. The source asserts that the construction proving Theorem 1 carries over: the sender runs $\sigma^*$, conducts no additional experiments on the path, and the receiver breaks ties in the sender's favour.
--
--   **Formalization Note.** The equilibrium must also prescribe optimal continuations after deviations to other initial experiments. There, the receiver's belief at the initial information set is pinned down by Bayes' rule over the types (including type $0$) that stop immediately.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, footnote 10, Section 3.2, p. 10 (PDF 11)

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief

open MeasureTheory

namespace SelectiveDisclosure

theorem footnote_10_existence {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    [Nonempty A] (E : Environment Θ A) (hA1 : E.Assumption1)
    (σstar : ProbabilityMeasure (Belief Θ)) (hA2 : E.IsUniqueOptimal σstar) :
    (∀ π : Belief Θ, Induces σstar π → E.StronglyCredible (π : Θ → ℝ)) →
      ∀ p : PMF ℕ, ∃ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A)
        (ν : ConditionalLaw (Play Θ)),
        IsPEBE E p σs α ν ∧ senderPayoff E p σs α = E.Vbar := by sorry

end SelectiveDisclosure
