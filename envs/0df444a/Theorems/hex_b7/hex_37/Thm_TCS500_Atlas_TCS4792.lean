-- Prove2me | Theorems.hex_b7.hex_37.Thm_TCS500_Atlas_TCS4792
-- name    : TCS500.Atlas.TCS4792
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:14.331179+00:00
-- url     : https://prove2.me/theorems/b737e73c-bb6f-5af9-839c-f620b643a217
-- title:
--   Multiclass sample compression from binary compression (TCS-4792)
-- statement:
--   Is the following implication valid for every function $f:\mathbb N_0\to\mathbb N_0$? Suppose every nonempty binary concept class $B\subseteq\{0,1\}^{U}$ on every nonempty domain $U$, with finite VC dimension $v$, admits an exact realizable sample compression scheme of size at most $f(v)$. Must there exist an integer $A_f\ge1$ such that every nonempty multiclass concept class $H\subseteq Y^X$, on arbitrary nonempty sets $X,Y$ and with finite graph dimension $d$, admits such a scheme of size at most
--
--   $$
--   A_f f(d)?
--   $$
--
--    The constant may depend on the chosen binary bound $f$, but not on $X,Y,H,d$, the sample size or the labels occurring in a sample. Label sets may be infinite. No properness, majority-vote form, stability, effectiveness or computational efficiency of the compression schemes is assumed. This restores the hypothesis omitted from the imported source sentence: the question concerns transfer of an arbitrary universal binary compression bound, not just existence of some graph-dimension bound.
--
--   $\mathbb N_0=\{0,1,2,\ldots\}$. A concept is a function assigning a label to every instance. A finite labeled sample is a sequence $S=((x_1,y_1),\ldots,(x_n,y_n))$; repetitions and the empty sample are allowed. It is realizable by $H$ if a single $h\in H$ satisfies $h(x_i)=y_i$ for every $i$. A compression scheme for the fixed class is a pair of deterministic set functions
--
--   $$
--   \kappa:(X\times Y)^*\to(X\times Y)^*\times\{0,1\}^*,\qquad \rho:(X\times Y)^*\times\{0,1\}^*\to Y^X.
--   $$
--
--    Writing $\kappa(S)=(S',b)$, every labeled record in $S'$ must occur in $S$. Following the source’s explicit convention that subset notation for sequences means inclusion of their underlying sets, the retained list may be reordered and may repeat a retained record. Every occurrence counts toward its length. No new or relabeled record may be introduced. The bit string $b$ is auxiliary information. Size at most $s$ means $|S'|+|b|\le s$ on every finite input sample. The reconstruction receives only $S',b$, not the original sample, its length, or the original positions of retained records. One retained labeled record costs one unit; one auxiliary bit costs one unit. Domain points and labels are mathematical objects, not charged by bit length. Exact realizable consistency means $\rho(\kappa(S))(x_i)=y_i$ for every record of every realizable $S$. The reconstructed function need not belong to $H$, and no accuracy requirement is imposed on unrealizable samples. Both functions may depend on the complete class, but the same pair must work at all sample sizes. There is no randomness or failure probability. A binary class has VC dimension $v$ when $v$ is the largest size of a set of distinct domain points on which all binary label patterns occur. A multiclass class graph-shatters distinct points $x_1,\ldots,x_r$ if there are reference labels $a_1,\ldots,a_r\in Y$ such that every subset $I\subseteq[r]$ has a hypothesis with $h(x_i)=a_i$ exactly for $i\in I$. The graph dimension is the largest such $r$. Only classes of finite dimension enter the implication; dimension zero permits a size-zero scheme because all hypotheses agree pointwise. No monotonicity or computability assumption is placed on $f$.
--
--   Prove the universal implication in Lean, or prove its logical negation. A positive answer must show that every binary bound satisfying the premise transfers with a constant $A_f$ uniform over all multiclass classes and all sample sizes; an effective black-box procedure is not required. A negative answer must exhibit one function $f$ that really bounds compression for every binary class as stated, and prove that for every integer $A\ge1$ some finite-graph-dimension multiclass class admits no compression scheme of size at most $Af(d)$. Merely showing failure of a particular reduction does not refute the implication. A result with an extra label-count factor, an added structural requirement on the binary reconstruction, or a substituted dimension does not settle this question. The assertion concerns exact consistency and constant-factor size transfer; there is no numerical error tolerance.
-- source:
--   TCS-4792, Multiclass sample compression from binary compression, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-4792. Idan Attias; Steve Hanneke; Arvind Ramaswami Sample Compression Scheme Reductions, ALT 2025, PMLR 272, pp. 134–162; Definition 1 with its subset convention, Definition 3, Theorem 4, Open Problem 5, Theorems 7 and 9, Appendix B https://proceedings.mlr.press/v272/attias25a.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Learning.lean (Atlas500.B.tcs4792).

import Definitions.hex_45.hex_56.Def_TCS500_B_Learning

theorem TCS500.Atlas.TCS4792 :
    Atlas500.B.tcs4792 := by sorry
