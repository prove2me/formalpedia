-- Prove2me | Theorems.hex_5e.hex_1a.Thm_TCS500_Atlas_TCS7259
-- name    : TCS500.Atlas.TCS7259
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:00.153994+00:00
-- url     : https://prove2.me/theorems/5e1aae16-bba4-54ea-b34f-3f712da8616b
-- title:
--   Two-dimensional sandpile prediction in NC (TCS-7259)
-- statement:
--   Is the language $\mathrm{SP}_2$ defined below in logspace-uniform $\mathrm{NC}$? An instance explicitly supplies a finite stable rectangular array of sand grains and cells $p,q$ inside that rectangle. Extend the array by zero to all of $\mathbb Z^2$, add one grain at $p$, and accept exactly when $q$ eventually topples under the simultaneous four-neighbor rule. The question concerns one uniform circuit family with polynomial size and polylogarithmic depth for all input lengths.
--
--   Let $W,H\ge1$, let $B=\{0,\ldots,W-1\}\times\{0,\ldots,H-1\}$, let $c:B\to\{0,1,2,3\}$, and let $p=(p_x,p_y),q=(q_x,q_y)\in B$. Define $\bar c(v)=c(v)$ on $B$ and $\bar c(v)=0$ elsewhere in $\mathbb Z^2$. Set $c_0(v)=\bar c(v)+\mathbf1_{\{v=p\}}$. With
--
--
--   $$
--
--   E=\{(1,0),(-1,0),(0,1),(0,-1)\},
--
--   $$
--
--
--   define, for every integer $t\ge0$ and every $v\in\mathbb Z^2$,
--
--
--   $$
--
--   c_{t+1}(v)=c_t(v)-4\mathbf1_{\{c_t(v)\ge4\}}+
--   \sum_{e\in E}\mathbf1_{\{c_t(v-e)\ge4\}}.
--
--   $$
--
--
--   Here $\mathbf1_A$ is $1$ when assertion $A$ holds and $0$ otherwise. Every unstable cell topples once per simultaneous round; its threshold and the number of grains sent to each neighbor are fixed. The required output is $1$ exactly when $\exists t\ge0:\ c_t(q)\ge4$. All cells outside the supplied rectangle participate in the same dynamics. There is no absorbing boundary, periodic identification, missing neighbor or cell-dependent weight.
--
--   For a nonnegative integer $z$, let $s(z)$ be its ordinary binary expansion without leading zeros, using $s(0)=0$, and let $b(z)=|s(z)|$. Encode $z$ as $1^{b(z)}0s(z)$. A valid binary input is the concatenation of these codes for $W,H,p_x,p_y,q_x,q_y$, followed by exactly $2WH$ bits encoding the entries of $c$: list rows in increasing $y$, and within each row increasing $x$, using $00,01,10,11$ for $0,1,2,3$. Dimensions must be positive and the encoded coordinates must belong to $B$. Strings not meeting these conditions are rejected. Let $N$ be the complete binary string length, including all array entries. Extra zero rows or columns are permitted, but their entries still count; this is not a sparse or succinct configuration encoding.
--
--   Membership in logspace-uniform $\mathrm{NC}$ means that there exist fixed integers $a,k\ge1$, a fixed real $K\ge1$, and a deterministic finite Turing-machine program generating a Boolean circuit $C_N$ from the unary input $1^N$, for every $N\ge0$. It must halt, use at most $K\log_2(N+2)$ work-tape cells, and write an explicit gate-and-wire description to a write-only output tape. Its input tape is read-only. The circuit has $N$ input bits and one output, uses AND and OR gates of fan-in two, NOT gates of fan-in one and constants $0,1$, has at most $K(N+2)^a$ gates and depth at most $K(\log_2(N+2))^k$, and decides $\mathrm{SP}_2$ exactly on all length-$N$ strings. Gate descriptions use binary indices in topological order and specify the output gate. There is no advice or oracle. The constants, circuit generator and gate basis are independent of the instance. Randomized error is not allowed; no time $t$ is supplied as part of the instance.
--
--   Give a complete mathematically correct Lean proof of membership of this language in the specified uniform circuit class, or a complete Lean proof that no such circuit family and generator exist. Polynomial sequential simulation alone is insufficient. A proof of P-completeness under logspace reductions would imply nonmembership only with the additional assumption that P differs from NC; it is not an unconditional negative answer.
-- source:
--   TCS-7259, Two-dimensional sandpile prediction in NC, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7259. Pablo Concha-Vega; Kévin Perrot Timed Prediction Problem for Sandpile Models, Posted 26 June 2025; Section 2, pages 2–4, parallel update on the infinite lattice, finite stable configurations, N-PRED and N-TIMED-PRED; introduction, von Neumann case https://arxiv.org/abs/2506.21084v1. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Uniform.lean (AtlasA.TCS7259).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS7259 :
    AtlasA.TCS7259 := by sorry
