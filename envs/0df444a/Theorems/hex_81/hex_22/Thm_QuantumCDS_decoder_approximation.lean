-- Prove2me | Theorems.hex_81.hex_22.Thm_QuantumCDS_decoder_approximation
-- name    : QuantumCDS.decoder_approximation
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:21:36.362368+00:00
-- url     : https://prove2.me/theorems/8122a272-3cc6-5bba-804a-beff82488c82
-- title:
--   Uniform approximation of optimal Bell recovery by entropy deficits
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
--   For every $0<\eta<1/10$ and $c\ge1$ there are constants $C\ge1$ and $K>0$ depending only on these parameters. For every $n,b$ as above and every such table prepared with $(c,b)$, there are finitely many real coefficients $a_i$ and tables $N^i$ prepared with $(C,b)$, each on a finite bipartite space of joint dimension $D_i$, such that
--
--   $$
--   \sum_i |a_i|\le K,\qquad
--   \left|p_{xy}-\sum_i a_i\bigl(\log_2 D_i-S(N^i_{xy})\bigr)\right|\le\eta
--   \quad\text{for every }x,y.
--   $$
--
--   Here $S$ denotes von Neumann entropy in bits.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/Proofs.lean#L36-L37

import Definitions.hex_8c.hex_71.Def_SqrtCDS_Recovery

open QuantumCDS

theorem QuantumCDS.decoder_approximation : DecoderApproximation := by sorry
