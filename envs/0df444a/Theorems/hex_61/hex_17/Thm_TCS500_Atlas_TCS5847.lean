-- Prove2me | Theorems.hex_61.hex_17.Thm_TCS500_Atlas_TCS5847
-- name    : TCS500.Atlas.TCS5847
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:08.691837+00:00
-- url     : https://prove2.me/theorems/6117e02f-6984-5197-83c8-e96f2239b594
-- title:
--   Linear conditional-information bounds for VC learning (TCS-5847)
-- statement:
--   Does there exist a universal constant $c>0$ such that the following holds? For every nonempty Boolean hypothesis class $H\subseteq\{0,1\}^{X}$ of finite VC dimension $d\ge1$, and every integer $n\ge d$, there is a proper randomized learner $A:(X\times\{0,1\})^n\to H$ satisfying both
--
--   $$
--   \forall P,\quad \operatorname{CMI}_{P}(A)\le cd
--   $$
--
--    and
--
--   $$
--   \forall s\in(X\times\{0,1\})^n,\quad \mathbb E_{W\sim A(s)}\widehat L_s(W)\le\inf_{h\in H}\widehat L_s(h)+c\sqrt{d/n}?
--   $$
--
--    The first quantifier ranges over all labeled-data distributions in the measurable model below, including nonrealizable distributions. The second ranges over every deterministic sample, including samples with conflicting labels. The same learner must satisfy both guarantees; it may depend on $H,n$, but not on $P$. This is the original source’s main agnostic Conjecture 6, recovered from the imported introduction excerpt, not its different realizable or improper variants.
--
--   A hypothesis is a total function $h:X\to\{0,1\}$. A finite set $V\subseteq X$ is shattered if every map $V\to\{0,1\}$ is the restriction of a hypothesis in $H$; the VC dimension is the supremum of sizes of shattered finite sets. For a labeled sequence $s=((x_i,y_i))_{i=1}^n$, its empirical zero-one loss is $\widehat L_s(h)=n^{-1}\sum_{i=1}^n\mathbf1\{h(x_i)\ne y_i\}$. Samples are ordered and may contain repeated points. Proper means that every output is a member of $H$, rather than an arbitrary Boolean predictor. The expected empirical loss averages only the learner’s private randomness, with the input sequence held fixed. There is no running-time, finite encoding, efficient evaluation, or finite/countable-domain restriction.
--
--   The following explicit measurable-kernel convention makes the source’s probability notation meaningful. Equip $X$ and the hypothesis space $H$ with sigma-algebras for which evaluation $(h,x)\mapsto h(x)$ is jointly measurable; binary labels have all subsets. The statement quantifies over such measurable presentations of the classes. A randomized learner is a probability kernel from the product sample space into $H$: for each input it assigns a probability distribution on $H$, and probabilities of measurable output events vary measurably with the input. Deterministic learners are included. All distributions $P$ on the labeled product space are allowed. This is a stated probability-interface convention, not a finite-domain specialization, a premise that a measurable empirical-risk minimizer exists, or a claim about nonmeasurable learning rules. It should be retained explicitly in a formalization.
--
--   For $\operatorname{CMI}_{P}(A)$, draw a supersample $\widetilde Z=(Z_{i,b})_{1\le i\le n,\ b\in\{0,1\}}$ of $2n$ independent labeled examples from $P$, and independently draw a uniformly random selector $B\in\{0,1\}^n$. Let $\widetilde Z_B=(Z_{i,B_i})_{i=1}^n$, then draw $W$ from the kernel $A(\widetilde Z_B)$ using no access to the unselected examples. Define
--
--   $$
--   \operatorname{CMI}_{P}(A)=I(W;B\mid\widetilde Z)=n-H(B\mid W,\widetilde Z)
--   $$
--
--    in bits. Here $H(B\mid W,\widetilde Z)=\mathbb E[-\sum_{b\in\{0,1\}^n}p_b\log_2 p_b]$, where $p_b=\mathbb E[\mathbf1\{B=b\}\mid\sigma(W,\widetilde Z)]$, and $0\log_2 0=0$. This finite-selector definition uses conditional expectation and does not need pointwise conditional densities on arbitrary domains. The quantity lies between zero and $n$. It measures the complete hypothesis-valued output $W$ under its stated measurable structure, not merely the labels it predicts on the supersample and not the learner’s unreleased random seed. Changing logarithm base only rescales the universal constant. The learner cannot see $P$, the supersample or selector as additional inputs. The accuracy slack and information constant are uniform over all classes, dimensions and sample sizes; a bound with an extra $\log n$, or with a class-dependent constant, is a different assertion.
--
--   Give a Lean-checked proof of Conjecture 6 in the explicitly stated probability convention, or prove its logical negation. A positive answer supplies one universal $c$ and a proper probability kernel for every admitted $H,n$, with the distribution-uniform CMI bound and pointwise empirical-loss bound both established. A negative answer must show that for every proposed $c>0$, some admitted class and sample size defeat every proper kernel: either some distribution violates the information bound, or some deterministic sample violates the expected empirical-loss bound. A counterexample only to exact consistency or to empirical loss $O(d/n)$ does not refute the allowed $O(\sqrt{d/n})$ slack here. A generalization bound using a different information quantity, an improper output, or a distribution-dependent learner does not prove this claim. The target is existence with universal constants, not a numerical quantity requiring additive approximation.
-- source:
--   TCS-5847, Linear conditional-information bounds for VC learning, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-5847. Thomas Steinke; Lydia Zakynthinou Open Problem: Information Complexity of VC Learning, COLT 2020, PMLR 125:3857–3863; Definition 3, Theorems 4–5 and §2.3 Conjecture 6; Conjectures 7–8 and the properness paragraph are distinct variants https://proceedings.mlr.press/v125/steinke20b.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ExtendedStatistics.lean (Atlas500.B.Extended.conditionalInformation).

import Definitions.hex_db.hex_52.Def_TCS500_B_Interactive

theorem TCS500.Atlas.TCS5847 :
    Atlas500.B.Extended.conditionalInformation := by sorry
