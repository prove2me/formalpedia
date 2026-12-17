-- Prove2me | Theorems.hex_b7.hex_55.Thm_QuantumCDS_recovery_bound
-- name    : QuantumCDS.recovery_bound
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:21:46.648504+00:00
-- url     : https://prove2.me/theorems/b7557ee8-54c8-5058-914a-206f09718cb2
-- title:
--   Walsh correlation of optimal Bell recovery forces a square-root lower bound
-- statement:
--   Take $n$-bit inputs $x,y$ and a real scale $b\ge\max\{1,\log_2(n+2)\}$. A table of density matrices $M_{xy}$ on two finite-dimensional spaces of joint dimension $D$ is prepared with parameters $(c,b)$ if
--
--   $$
--   D M_{xy}\preceq 2^{cb} I_D
--   $$
--
--   for every pair, and for each $0<\xi<1/2$ there is an approximation by local complex matrices satisfying
--
--   $$
--   \left\|M_{xy}-\sum_{t=1}^r U_t(x)\otimes V_t(y)\right\|_1\le\xi
--   \quad\text{for all }x,y,\qquad
--   \log_2(1+r)\le c\bigl(b+\log_2(1/\xi)\bigr).
--   $$
--
--   The norm is the full trace norm. For a table on $(Q\otimes A)\otimes B$ with $Q$ a qubit, let $p_{xy}$ be the supremum probability of passing the standard Bell test on $Q$ and a qubit decoded jointly from $A,B$. The decoder can depend on both inputs.
--
--   For every $h>0$ and $c\ge1$ there are $d>0$ and $n_0$ depending only on $h,c$ such that for every $n\ge n_0$, every admissible scale and every such table prepared with $(c,b)$,
--
--   $$
--   \left|\mathbb E_{x,y}(-1)^{x\cdot y}p_{xy}\right|\ge h
--   \quad\Longrightarrow\quad b\ge d\sqrt n.
--   $$
--
--   The expectation uses independent uniform strings and the binary dot product.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/Proofs.lean#L39-L40

import Definitions.hex_8c.hex_71.Def_SqrtCDS_Recovery

open QuantumCDS

theorem QuantumCDS.recovery_bound : RecoveryBound := by sorry
