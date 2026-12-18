-- Prove2me | Theorems.hex_8d.hex_48.Thm_SelectiveDisclosure_disc_optimal
-- name    : SelectiveDisclosure.disc_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:22:25.335485+00:00
-- url     : https://prove2.me/theorems/8d4894f5-afba-59c4-a9ee-4952216ca704
-- title:
--   Disclosing only payoff-maximizing sets is optimal at disclosure information sets
-- statement:
--   Fix the receiver's strategy $\alpha$, a type $t$ and a full sender history $h^s$ at which the sender has stopped experimenting. For a disclosed index set $D$, let $v(D)=\mathbb E_{a\sim\alpha(h^s_D)}u^s(a)$ be the sender's expected payoff at the receiver information set $h^s_D$ obtained by disclosing $D$.
--
--   Suppose the sender strategy $\sigma^s$ discloses at $(t,h^s)$ only payoff-maximizing sets:
--   $$
--   \sigma^s_{t,h^s}(D)>0\ \Longrightarrow\ v(D')\le v(D)\quad\text{for every } D'.
--   $$
--   Then for every nonnegative weight vector $b$ on $\Theta$ (in particular every belief of the sender at the disclosure information set $(t,h^s)$) and every sender strategy $\sigma^{s\prime}$,
--   $$
--   \sum_{\theta}b(\theta)\,\mathbb E_{D\sim\sigma^{s\prime}_{t,h^s}}v(D)\;\le\;\sum_{\theta}b(\theta)\,\mathbb E_{D\sim\sigma^{s}_{t,h^s}}v(D).
--   $$
--
--   This is the disclosure part of sequential rationality in a perfect extended Bayesian equilibrium (Definition 3, condition 1): because the sender's payoff depends only on the receiver's action, the optimal disclosure at a disclosure information set does not depend on the sender's belief.
--
--   **Formalization Note** The two sides are `contValueDisc E σs' α t hs b` and `contValueDisc E σs α t hs b`.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Appendix A, Definition 3, condition 1 (sequential rationality at disclosure information sets), pp. 20-21

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE

namespace SelectiveDisclosure

theorem disc_optimal {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    (E : Environment Θ A) (α : ReceiverStrategy Θ A) (σs σs' : SenderStrategy Θ)
    (t : ℕ) (hs : Hist Θ) (b : Θ → ℝ) (hb : ∀ θ, 0 ≤ b θ)
    (hopt : ∀ D, σs.disclose t hs D ≠ 0 → ∀ D',
      recvValue E α (disclosed hs D') ≤ recvValue E α (disclosed hs D)) :
    contValueDisc E σs' α t hs b ≤ contValueDisc E σs α t hs b := by sorry

end SelectiveDisclosure
