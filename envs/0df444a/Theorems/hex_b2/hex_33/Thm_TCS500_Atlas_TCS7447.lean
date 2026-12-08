-- Prove2me | Theorems.hex_b2.hex_33.Thm_TCS500_Atlas_TCS7447
-- name    : TCS500.Atlas.TCS7447
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T18:02:36.952649+00:00
-- url     : https://prove2.me/theorems/b2339bb7-dc37-5698-b280-83e9bd28449c
-- title:
--   Fixed-accuracy proper online reinforcement learning with spanning capacity (TCS-7447)
-- statement:
--   For every finite layered episodic decision process and nonempty class $\Pi$ of deterministic policies described below, can an online learner return a member $\widehat\pi\in\Pi$ with
--   $$
--   \Pr\!\left[V(\widehat\pi)\ge \max_{\pi\in\Pi}V(\pi)-1/100\right]\ge 2/3
--   $$
--    after at most $p(H,C(\Pi),\log(1+|\Pi|))$ complete episodes, for one universal polynomial $p$? Here $H$ is the horizon and $C(\Pi)$ is the deterministic spanning capacity of the class.
--
--   ### Definitions and conventions
--
--   An instance description specifies a horizon $H\ge1$, finite nonempty disjoint state layers $S_1,\ldots,S_H$, a designated initial state $s_0$ in $S_1$, a fixed action set {0,1}, and a nonempty finite class $\Pi$ of deterministic policies. A policy is a table assigning one action to every state; the layer identifies time. The learner receives all these tables. The unknown MDP has arbitrary stochastic transitions from layer h to h+1, and a terminal reward in [0,1] whose distribution depends on the last state and action. Earlier rewards are zero. All probability distributions may have arbitrary real probabilities. The value $V(\pi)$ is expected terminal reward from $s_0$.
--
--   Each episode starts afresh at $s_0$ and follows the actual transitions for H steps. The learner observes visited states, chosen actions and the terminal reward. During training it may choose arbitrary randomized actions based on the entire history, including previous episodes. It cannot reset to an intermediate state, sample a chosen transition or inspect the transition/reward tables. There is no computation or policy-evaluation cost restriction: this is statistical complexity with measurable randomized learning rules.
--
--   To define $C(\Pi)$, replace the stochastic dynamics by any deterministic transition tables on the same layers, actions and start state. At a given layer $h$, each policy follows a unique trajectory and visits one state-action pair. Count the distinct pairs reached at that layer by at least one policy in $\Pi$. The maximum of this count over all deterministic transition tables and all layers is $C(\Pi)$. The actual learning guarantee ranges over all allowed stochastic dynamics and reward laws. The learner may depend on the known instance description and class, with no access to the unknown laws except through complete episodes. The same polynomial bounds all descriptions and all interaction histories. All probabilities include the learner’s randomness and the random episodes.
--
--   ### Answer criterion
--
--   Prove or refute the displayed bound in Lean with fixed accuracy $1/100$, confidence $2/3$, proper output and the stated online access. Constants and polynomial degrees must be uniform in the layers, horizon and policy class. A negative answer must rule out every such polynomial at this fixed accuracy.
-- source:
--   TCS-7447, Fixed-accuracy proper online reinforcement learning with spanning capacity. https://vaclavrozhon.github.io/atlas/#TCS-7447
--   Zeyu Jia; Gene Li; Alexander Rakhlin; Ayush Sekhari; Nathan Srebro When is Agnostic Reinforcement Learning Statistically Tractable? 2023 Abstract and online-versus-generative discussion; this card specifies a quantitative proper-learning variant. https://arxiv.org/abs/2310.06113
--   Gene Li Agnostic Reinforcement Learning: Foundations and Algorithms 2025 §5.4, Question 5.1 asks for an upper bound with spanning-capacity-dependent accuracy dependence. The benchmark fixes accuracy, confidence, and the finite episodic setup below. https://arxiv.org/html/2506.01884v1#S5.SS4

import Definitions.hex_6b.hex_4e.Def_TCS500_Target_7447

theorem TCS500.Atlas.TCS7447 :
    Atlas500.B.Extended.tcs7447PolynomialEpisodes := by sorry
