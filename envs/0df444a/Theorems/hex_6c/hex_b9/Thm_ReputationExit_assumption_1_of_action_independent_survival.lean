-- Prove2me | Theorems.hex_6c.hex_b9.Thm_ReputationExit_assumption_1_of_action_independent_survival
-- name    : ReputationExit.assumption_1_of_action_independent_survival
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:19:11.321485+00:00
-- url     : https://prove2.me/theorems/6cb9d67f-d0d5-548f-80b4-ce5efc23ae73
-- title:
--   Assumption 1 holds when survival is action-independent and $0$ uniquely maximises $v$
-- statement:
--   This is the remark following Assumption 1 in Section 2.1 of Luo, *Reputation in the Shadow of Exit* (p. 8): "When $f$ is independent of $c$ and strictly positive (i.e. depends only on $a$, as is the case for both of our applications), Assumption 1 is satisfied so long as $\{0\}=\operatorname{argmax}_{c\in C}v(a,c)$."
--
--   Let $G$ be a stage game with long-run action set $C\ni0$, long-run flow payoff $v(a,c)$ and survival probability $f(a,c)$. Suppose that:
--
--   1. survival does not depend on the long-run action: $f(a,c)=f(a,d)$ for all pure profiles $a$ and all $c,d\in C$;
--   2. survival is strictly positive: $f(a,c)>0$;
--   3. $0$ is the unique maximiser of the flow payoff: $\{0\}=\operatorname{argmax}_{c\in C}v(a,c)$ for every $a$.
--
--   Then Assumption 1 holds: for every $a$ and every continuation value $m\ge0$,
--   $$\{0\}=\operatorname*{argmax}_{c\in C}f(a,c)\big[v(a,c)+m\big]=\operatorname*{argmax}_{c\in C}v(a,c).$$
--
--   The result reduces Assumption 1 to a dominance condition on stage payoffs whenever exit is driven only by the short-run players' actions, as in the chain store game and the regime change game.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 2.1, remark after Assumption 1, p. 8

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, Section 2.1, p. 8: "When f is independent of c and strictly positive, ... Assumption 1 is satisfied so long as {0} = argmax_{c∈C} v(a,c)." -/
theorem assumption_1_of_action_independent_survival {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    (G : StageGame n A Y)
    (hf : ∀ a, ∀ c ∈ G.C, ∀ d ∈ G.C, G.f a c = G.f a d)
    (hpos : ∀ a, ∀ c ∈ G.C, 0 < G.f a c)
    (hv : ∀ a, {c ∈ G.C | ∀ d ∈ G.C, G.v a d ≤ G.v a c} = {0}) :
    G.Assumption1 := by sorry

end ReputationExit
