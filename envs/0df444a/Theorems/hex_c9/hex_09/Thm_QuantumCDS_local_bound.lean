-- Prove2me | Theorems.hex_c9.hex_09.Thm_QuantumCDS_local_bound
-- name    : QuantumCDS.local_bound
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:21:20.372265+00:00
-- url     : https://prove2.me/theorems/c909d0f5-2ae9-5ec6-8242-cdb16bb9a1c4
-- title:
--   Optimal Bell recovery with Walsh correlation requires both shared entropy and communication
-- statement:
--   Let $x,y$ be independent uniform $n$-bit strings. The senders share a finite-dimensional state $\omega_{LR}$ independent of the inputs, possibly mixed. They apply local isometries
--
--   $$
--   A_x\colon L\to Q\otimes X\otimes U,\qquad
--   B_y\colon R\to Y\otimes V
--   $$
--
--   with $Q$ a qubit. Discard $X,Y$. For each pair let $p_{xy}$ be the supremum probability of passing the standard Bell test on $Q$ and a qubit decoded jointly from $U,V$. The decoder may depend on both strings.
--
--   For every $g>0$ there are $c>0$ and $n_0$ depending only on $g$ such that for all $n\ge n_0$, if
--
--   $$
--   \left|\mathbb E_{x,y}(-1)^{x\cdot y}p_{xy}\right|\ge g,
--   $$
--
--   then the two costs satisfy
--
--   $$
--   \min\{S(\omega_L),S(\omega_R)\}\ge c\sqrt n,
--   \qquad \log_2\dim U+\log_2\dim V\ge c\sqrt n.
--   $$
--
--   The dot product is binary and the marginal von Neumann entropies are in bits.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/Proofs.lean#L45-L45

import Definitions.hex_8c.hex_71.Def_SqrtCDS_Recovery

open QuantumCDS

theorem QuantumCDS.local_bound : LocalBound := by sorry
