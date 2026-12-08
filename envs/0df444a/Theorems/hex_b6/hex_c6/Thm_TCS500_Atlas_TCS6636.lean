-- Prove2me | Theorems.hex_b6.hex_c6.Thm_TCS500_Atlas_TCS6636
-- name    : TCS500.Atlas.TCS6636
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:34.441483+00:00
-- url     : https://prove2.me/theorems/b6c64d08-2ba4-5800-a279-edd91b418be9
-- title:
--   Bodirsky–Pinsker conjecture (TCS-6636)
-- statement:
--   For every countable finitely bounded homogeneous relational structure $A$ over a finite signature, and every first-order reduct $B$ of $A$ with a finite relational signature, is
--
--
--   $$
--   \operatorname{CSP}(B)\in\mathrm{P}\quad\lor\quad\operatorname{CSP}(B)\text{ is NP-complete}\ ?
--   $$
--
--
--   NP-completeness uses deterministic polynomial-time many-one reductions. The templates are fixed before the finite input is supplied. This is the unconditional complexity dichotomy, without requiring an algebraic criterion identifying the two sides.
--
--   A finite relational signature is a finite list of relation symbols, each with a fixed positive integer arity. A structure $D$ interprets an $r$-ary symbol as a subset $R^D\subseteq D^r$ of tuples over its domain. Countable means finite or countably infinite. Empty domains, if admitted, have trivial CSPs and do not affect the question. Nullary relations can likewise be processed separately.
--
--   The induced substructure on a subset $S$ of a domain restricts every relation to tuples from $S$. An embedding is an injective map $e:D\to E$ with $\bar d\in R^D$ if and only if $e(\bar d)\in R^E$ for every relation and tuple; it preserves both presence and absence of relation tuples. An isomorphism is a bijective embedding, and an automorphism is an isomorphism from a structure to itself. The structure $A$ is homogeneous when every isomorphism between two finite induced substructures extends to an automorphism of $A$.
--
--   The structure $A$ is finitely bounded when there is a finite list $\mathcal N$ of finite structures in its signature such that, for every finite structure $D$ in that signature,
--
--
--   $$
--   D\text{ embeds into }A\quad\Longleftrightarrow\quad\text{no }N\in\mathcal N\text{ embeds into }D.
--   $$
--
--
--   Thus the finite patterns occurring inside $A$ are precisely those avoiding finitely many forbidden induced patterns. Homogeneity is an additional condition, not part of finite boundedness alone.
--
--   A first-order reduct $B$ has the same domain as $A$. Each of its finitely many relations is defined by a fixed first-order formula over the relations of $A$ and logical equality, using Boolean connectives and quantifiers over elements of $A$, without naming parameters. It may forget original relations and introduce newly definable ones. Both signatures, $A,B$, the defining formulas and a finite bound list witnessing the hypothesis are fixed; none is an input to the individual CSP.
--
--   An input $I$ has finite domain $[n]$, $n\geq0$, and an explicit list of tuples for each relation in the signature of $B$. A homomorphism $h:I\to B$ is any map such that $(i_1,\ldots,i_r)\in R^I$ implies $(h(i_1),\ldots,h(i_r))\in R^B$. It need not be injective and need not preserve absence of tuples. The decision problem accepts exactly when such a map exists. Repeated coordinates and isolated input elements are allowed; duplicate listed tuples are harmless. The empty input has the empty homomorphism.
--
--   Encode $n$ in unary and each relation by a unary list length followed by binary tuple coordinates, in fixed signature order, with delimiters. Let $L$ be total bit length. Invalid encodings are rejected. Polynomial time means a deterministic multitape Turing machine halts correctly on every input within $C(L+1)^k$ bit steps for constants $C,k$ depending on $B$. No randomness, infinite-domain oracle, advice, supplied homomorphism, common polynomial exponent or algorithm choosing the correct side from template descriptions is required.
--
--   Use the shared definition of [NP](https://vaclavrozhon.github.io/atlas/definitions.html#p-np). A problem $Q$ is NP-hard under the stated reductions when, for every $K\in\mathrm{NP}$, a total deterministic polynomial-time function $f$ satisfies $x\in K$ if and only if $f(x)\in Q$. NP-complete means NP-hard and in NP. Every CSP in the displayed scope is already known to be in NP. The two alternatives are not required to be disjoint without a separation assumption: if $\mathrm{P}=\mathrm{NP}$, every such problem satisfies the first alternative.
--
--   Give a complete mathematically correct proof checked in Lean of the displayed proposition, or of its logical negation, retaining every permitted structure and reduct. A negative answer must establish one permitted $A,B$ for which $\operatorname{CSP}(B)$ is neither in P nor NP-complete under the stated many-one reductions; membership in NP already follows from the hypotheses. No separation assumption is added to the proposition. A classification for one reduct family, the first-order/logarithmic-space-hard boundary, or a procedure deciding an algebraic meta-problem does not prove the full dichotomy. The stronger algebraic tractability conjecture would suffice if proved, but is not substituted for the existing bare complexity target.
-- source:
--   TCS-6636, Bodirsky–Pinsker conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6636. Dmitriy Zhuk A Proof of the CSP Dichotomy Conjecture, FOCS 2017 precursor; Journal of the ACM 67(5), Article 30, DOI 10.1145/3402029; independent finite-domain proof by Bulatov, arXiv:1703.03021 https://arxiv.org/abs/1704.01914. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Databases.lean (TCS500.Full.D.bodirskyPinsker).

import Definitions.hex_37.hex_3c.Def_TCS500_D_Logic

theorem TCS500.Atlas.TCS6636 :
    TCS500.Full.D.bodirskyPinsker := by sorry
