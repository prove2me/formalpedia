-- Prove2me | Theorems.hex_b9.hex_21.Thm_TCS500_Atlas_TCS7167
-- name    : TCS500.Atlas.TCS7167
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:37.964165+00:00
-- url     : https://prove2.me/theorems/b92108f0-9f1a-58e6-9337-a0b4a1286991
-- title:
--   Existence of one-way functions (TCS-7167)
-- statement:
--   Does there exist a total deterministic polynomial-time computable function $f:\{0,1\}^{*}\to \{0,1\}^{*}$ such that, for every uniform probabilistic polynomial-time algorithm I and every integer $d\ge 1$, there is $n_{0}$ with $\Pr [f(I(1^{n},f(X)))=f(X)]\le n^{- d}$ for all $n\ge n_{0}$, where X is uniform on $\{0,1\}^{n}$ and the probability also includes the independent random coins of I?
--
--   The security parameter $n\ge 1$ is given in unary as $1^{n}$. A single deterministic Turing machine computes f on every finite binary string in time polynomial in its input length. Each inverter I is one classical randomized Turing machine with a worst-case polynomial running-time bound; its input contains $1^{n}$, so its running time and output length are polynomial in n. It receives $f(X)$, not X, and has no advice, oracle or secret information. An output Y succeeds exactly when $f(Y)=f(X)$; any preimage is accepted, even one of a different length from X. An explicit failure output is unsuccessful. No injectivity, permutation property or length preservation is imposed. Use the [negligible-function convention](https://vaclavrozhon.github.io/atlas/definitions.html#crypto) in $n$. The threshold $n_{0}$ can depend on I and d. Security is averaged over the uniformly sampled input and the inverter’s coins, and must hold for all sufficiently large n, not merely an infinite subsequence.
--
--   A positive resolution proves, without an unproved computational hardness assumption, that at least one f satisfies the stated efficiency and inversion bound. A negative resolution proves that every polynomial-time f has a polynomial-time inverter whose success is non-negligible: for some $d\ge 1$ it exceeds $n^{- d}$ for infinitely many n. A conditional construction or a failure of one particular candidate does not decide existence.
-- source:
--   TCS-7167, Existence of one-way functions, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7167. Leonid A. Levin The Tale of One-Way Functions, Original reference retained. The author’s arXiv version cs/0012023v5 (2003) was checked for the complete-function result and its conditional meaning. https://doi.org/10.1023/A:1023634616182. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Circuits.lean (Atlas500.B.tcs7167).

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations

theorem TCS500.Atlas.TCS7167 :
    Atlas500.B.tcs7167 := by sorry
