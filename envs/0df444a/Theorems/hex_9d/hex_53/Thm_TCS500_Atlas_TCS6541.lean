-- Prove2me | Theorems.hex_9d.hex_53.Thm_TCS500_Atlas_TCS6541
-- name    : TCS500.Atlas.TCS6541
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:14.621624+00:00
-- url     : https://prove2.me/theorems/9d533ab1-1ebe-575f-be2e-d5cd0c724944
-- title:
--   Linear-size sample compression (TCS-6541)
-- statement:
--   Is there a universal integer $C\ge1$ such that every nonempty Boolean concept class $H\subseteq\{0,1\}^{X}$ on an arbitrary set $X$, with finite VC dimension $d\ge1$, admits a labeled sample compression scheme with nonnegative integer kernel and side-information bounds $k,b$ satisfying
--
--   $$
--   k+b\le Cd?
--   $$
--
--    The scheme is exact on every finite $H$-realizable sample, stores an unordered subset of labeled sample records plus $b$ bits, and may reconstruct a predictor outside $H$. Its compressor, reconstructor, $k$, and $b$ may depend on the complete class, but the same scheme and bounds must work for all sample sizes. Only $C$ must be universal. This preserves the card’s previously selected linear-size, counted-side-information formulation.
--
--   A concept is a total Boolean function on $X$. A finite set $U\subseteq X$ is shattered by $H$ if $\{h|_U:h\in H\}=\{0,1\}^{U}$; the VC dimension is the largest cardinality of a shattered set. A finite labeled sample is a finite set $S\subseteq X\times\{0,1\}$. It is $H$-realizable if some $h\in H$ agrees with every pair in $S$; in particular, a realizable sample has no contradictory labels at the same point. The empty sample is allowed. A scheme consists of deterministic set maps $\kappa$ and $\rho$. For every realizable $S$, $\kappa(S)=(T,z)$, where $T\subseteq S$, $|T|\le k$, and $z\in\{0,1\}^{b}$. The reconstruction $\rho(T,z):X\to\{0,1\}$ is a total predictor satisfying
--
--   $$
--   \rho(\kappa(S))(x)=y\qquad\text{for every }(x,y)\in S.
--   $$
--
--    The reconstructor is defined for all possible finite labeled kernels of size at most $k$ and all $b$-bit strings, with consistency required only on actual compressed messages. It receives no original sample, sample size, omitted point, original index or ordering of retained examples. One retained labeled example costs one unit, even on a domain whose points have no finite binary descriptions; each side-information bit costs one unit. The retained set is unordered. A finite side alphabet $I$ instead of bit strings costs $\lceil\log_2|I|\rceil$ bits. Allowing variable-length strings of bounded length changes this linear-size question only by a constant factor if their lengths are encoded as part of the message. The compressor is required only on realizable samples. Reconstruction need not be proper, stable under deletion of unused records, computable, efficient, or measurable. No randomness or data-distribution promise is involved. Dimension zero is omitted from the display because a nonempty such class has one pointwise labeling and admits a scheme storing nothing. All classes of positive finite dimension, not just finite domains or finite classes, are included.
--
--   Give a Lean-checked proof of the stated universal linear bound, or of its logical negation. A positive answer must provide a single universal constant and, for each class, a valid compressor and reconstructor with the counted size bound holding on every realizable sample. A negative answer must show that for every integer $C\ge1$, some class of positive finite VC dimension admits no such scheme of size at most $Cd$. A lower bound against only proper, stable, efficient, or otherwise restricted reconstruction does not refute this unrestricted target. Neither does failure of a particular embedding construction. Free side information or free ordering of retained points is outside the model. The requirement is exact consistency and linear size with a universal constant; it asks for no additive numerical approximation.
-- source:
--   TCS-6541, Linear-size sample compression, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6541. Shay Moran; Amir Yehudayoff Sample compression schemes for VC classes, Corrected preprint v2, 14 April 2015; §1.2 defines unordered labeled kernels and finite side information; Theorems 1.3–1.4 give the exponential and dual-dimension bounds. Journal of the ACM 63(3), Article 21 (2016), DOI 10.1145/2890490 https://arxiv.org/abs/1503.06960v2. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Learning.lean (Atlas500.B.tcs6541).

import Definitions.hex_45.hex_56.Def_TCS500_B_Learning

theorem TCS500.Atlas.TCS6541 :
    Atlas500.B.tcs6541 := by sorry
