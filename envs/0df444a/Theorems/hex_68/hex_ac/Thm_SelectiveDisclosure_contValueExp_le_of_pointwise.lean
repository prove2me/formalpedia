-- Prove2me | Theorems.hex_68.hex_ac.Thm_SelectiveDisclosure_contValueExp_le_of_pointwise
-- name    : SelectiveDisclosure.contValueExp_le_of_pointwise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:07:38.700338+00:00
-- url     : https://prove2.me/theorems/68ac4d7b-8b21-5378-917f-a180c75ba4ed
-- title:
--   Pointwise bound on the sender's continuation payoff
-- statement:
--   Fix the receiver's strategy $\alpha$, a sender type $t$ and a sender history $h$ (initial pair first) with $|h|\le t+1$. For a full sender history $h^s$ and an index set $D$, write $h^s_D$ for the receiver information set obtained by disclosing $D$, and $v(h^s_D)=\mathbb E_{a\sim\alpha(h^s_D)}u^s(a)$ for the sender's expected payoff there.
--
--   Let $b$ be a nonnegative weight vector on $\Theta$ (for instance the sender's belief at the experimenting information set $(t,h)$) such that every state $\theta$ with $b(\theta)\neq0$ gives every pair of $h$ positive probability. Suppose that for every such $\theta$ there is a number $c(\theta)$ bounding the sender's payoff at every receiver information set reachable from $h$ in state $\theta$:
--   $$
--   v(h^s_D)\le c(\theta)\quad\text{whenever } h \text{ is a prefix of } h^s,\ |h^s|\le t+1,\ \sigma(s\mid\theta)>0 \text{ for every } (\sigma,s)\in h^s,
--   $$
--   and for every $D$. Then every sender strategy $\sigma^s$ has continuation payoff at $(t,h)$
--   $$
--   \sum_{\theta}b(\theta)\,\mathbb E^{\sigma^s}_{\theta,t,h}\big[v\big]\;\le\;\sum_\theta b(\theta)\,c(\theta).
--   $$
--
--   This pointwise bound is the basic tool for sequential rationality in the existence constructions (footnote 10 and Theorem 1): if the equilibrium strategy attains $c(\theta)$ in every state of positive belief, no deviation at $(t,h)$ is profitable.
--
--   **Formalization Note** The left side is `contValueExp E σs α t h b`; reachable histories are those extending `h` within the type's budget of $t$ additional experiments with all outcomes of positive probability in $\theta$.
-- source:
--   arXiv:2601.05914v1 (Bayesian Persuasion with Selective Disclosure), Appendix A Definition 3 condition 1 (sequential rationality at experimenting information sets), used in the existence arguments for footnote 10 and Theorem 1 (pp. 10-13, Appendix C)

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE

namespace SelectiveDisclosure

theorem contValueExp_le_of_pointwise {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    (E : Environment Θ A) (α : ReceiverStrategy Θ A) (σs : SenderStrategy Θ) (t : ℕ)
    (h : Hist Θ) (hlen : h.length ≤ t + 1) (b : Θ → ℝ) (hb0 : ∀ θ, 0 ≤ b θ)
    (hpos : ∀ θ, b θ ≠ 0 → ∀ x ∈ h, x.1 θ x.2 ≠ 0) (c : Θ → ℝ)
    (hc : ∀ θ, b θ ≠ 0 → ∀ (hs : Hist Θ) (D : Finset ℕ), h <+: hs → hs.length ≤ t + 1 →
      (∀ x ∈ hs, x.1 θ x.2 ≠ 0) → recvValue E α (disclosed hs D) ≤ c θ) :
    contValueExp E σs α t h b ≤ ∑ θ, b θ * c θ := by sorry

end SelectiveDisclosure
