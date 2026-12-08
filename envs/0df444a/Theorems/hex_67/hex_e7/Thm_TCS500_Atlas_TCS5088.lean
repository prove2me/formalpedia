-- Prove2me | Theorems.hex_67.hex_e7.Thm_TCS500_Atlas_TCS5088
-- name    : TCS500.Atlas.TCS5088
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T16:18:49.769901+00:00
-- url     : https://prove2.me/theorems/67e74db7-b101-5fca-8e5c-b6a16c53314c
-- title:
--   Fully polynomial learning of halfspace intersections on the uniform Boolean cube (TCS-5088)
-- statement:
--   Let $U_n$ be uniform on $\{-1,+1\}^n$. Is there a single randomized algorithm $A$ and a pair of constants $B,C\ge1$ with the following guarantee? For all integers $n,k\ge1$ and $t\ge3$, and for every intersection $f$ of at most $k$ affine halfspaces, $A(n,k,t)$ receives independent examples $(x,f(x))$ with $x\sim U_n$ and outputs a Boolean circuit $h$ such that
--
--   $$
--   \Pr\!\left[\Pr_{x\sim U_n}[h(x)\ne f(x)]\le 1/t\right]\ge 2/3.
--   $$
--
--   The total bit cost of learning, writing the circuit and evaluating it on a fresh input must be at most $B(n+k+t)^C$ on every run. The predictor may be any Boolean circuit.
--
--   ### Definitions and conventions
--
--   An affine halfspace assigns $+1$ to $x$ exactly when $\sum_{i=1}^n w_i x_i+b\ge0$, with arbitrary real coefficients. An intersection assigns $+1$ exactly when all its inequalities hold. The empty intersection is constantly positive. The learner knows the upper bound $k$, while the number of inequalities and all coefficients are hidden. There are no restrictions on margin, balance or coefficient size.
--
--   Each call for a labeled example gives an independent uniform sign vector with its exact target label. Every vector has mass $2^{-n}$. The fresh input in the inner probability is independent of training. The outer probability is over the training examples and the learner's private random bits. The only access to the target is through these examples.
--
--   Use a probabilistic multitape Turing machine with fair random bits and unary parameters $n,k,t$. Loading a labeled example costs $n+1$ bit operations. Encode the two signs as bits. The output is a finite acyclic Boolean circuit with AND, OR, NOT and constants and one output bit. Count training, reading examples, writing the circuit and worst-case evaluation on one $n$-bit input. The same program and constants must work for every parameter choice, target, sample history and coin history. The confidence is fixed at $2/3$, and the accuracy is $1/t$.
--
--   ### Answer criterion
--
--   Prove or refute the existence of the stated learner in Lean. A positive answer gives a uniform learner, universal polynomial constants and proofs of its resource and accuracy guarantees. A negative answer rules out every such learner and every choice of polynomial constants. A lower bound confined to proper learners or statistical-query learners addresses only a subclass.
-- source:
--   TCS-5088, Fully polynomial learning of halfspace intersections on the uniform Boolean cube. https://vaclavrozhon.github.io/atlas/#TCS-5088
--   Ilias Diakonikolas; Mingchen Ma; Lisheng Ren; Christos Tzamos Learning Intersections of Two Margin Halfspaces under Factorizable Distributions 2025 COLT 2025, PMLR 291:1472–1530; §1.1, PDF p. 5, asks the Gaussian and uniform-Boolean-cube fully-polynomial question; the main theorem instead treats two margin halfspaces with factorizable inputs https://proceedings.mlr.press/v291/diakonikolas25a.html

import Definitions.hex_45.hex_56.Def_TCS500_B_Learning

theorem TCS500.Atlas.TCS5088 :
    Atlas500.B.tcs5088 := by sorry
