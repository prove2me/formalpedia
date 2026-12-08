-- Prove2me | Theorems.hex_57.hex_18.Thm_TCS500_Atlas_TCS7116
-- name    : TCS500.Atlas.TCS7116
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:39.579197+00:00
-- url     : https://prove2.me/theorems/5718e7fb-b4ea-5ee4-ba04-8d967b6c58ef
-- title:
--   Universal representation of NP by \(\omega\)-categorical CSPs (TCS-7116)
-- statement:
--   For every language $L\subseteq\{0,1\}^*$ in $\mathrm{NP}$, does there exist a countable $\omega$-categorical relational structure $\Gamma$ in a finite relational signature such that
--
--
--   $$
--   L\equiv_T^p\operatorname{CSP}(\Gamma)\ ?
--   $$
--
--
--   The relation $\equiv_T^p$ means deterministic polynomial-time Turing reductions in both directions. This reduction convention follows the source’s accompanying non-dichotomy results and the explicit definition in the later monograph; Question 2 itself abbreviates it as polynomial-time equivalence.
--
--   A finite relational signature $\tau$ is a finite list of relation symbols, each with a fixed positive integer arity. A structure $\Gamma$ has a nonempty finite or countably infinite domain and an interpretation $R^\Gamma\subseteq\Gamma^r$ for each $r$-ary symbol. A homomorphism $h:I\to\Gamma$ maps elements of $I$ to domain values and preserves every positive relation tuple. It need not be injective and need not preserve absence of tuples.
--
--   An automorphism of $\Gamma$ is a bijection of its domain preserving both membership and nonmembership in every relation. It acts on an ordered tuple by applying the same bijection to all coordinates. Two tuples are in the same orbit if some automorphism maps one to the other. The structure is $\omega$-categorical here if for every positive integer $k$, there are only finitely many orbits of ordered $k$-tuples. For countably infinite structures in a finite signature, this is equivalent to their complete first-order theory having a unique countably infinite model up to isomorphism. Finite structures are admitted by the same orbit convention. The bound on the number of orbits can depend on $k$; no fixed global bound, algorithm for orbits, homogeneity or finite list of forbidden patterns is assumed.
--
--   A CSP instance is a finite $\tau$-structure $I$ with domain $[n]$, $n\geq0$, and explicitly listed relation tuples. It is accepted exactly when $I\to\Gamma$. Repeated coordinates and isolated elements are allowed; duplicate tuples are harmless. The empty structure has the empty homomorphism. Encode $n$ in unary, then in signature order each relation’s unary list length and its tuples of binary indices, with delimiters. Invalid encodings are rejected. This defines a total language $\operatorname{CSP}(\Gamma)$ of finite bit strings. The signature and structure are fixed for this language; no infinite table, presentation algorithm or value from $\Gamma$ is supplied with an instance.
--
--   A language lies in $\mathrm{NP}$ if membership is witnessed by a certificate of length polynomial in the input bit length and checked by a deterministic polynomial-time Turing machine. A reduction $K\leq_T^p Q$ is a deterministic oracle Turing machine deciding membership in $K$ using exact yes/no membership queries to $Q$. On every input $x$, all its computation, query writing and answer processing take at most $C(|x|+1)^d$ bit steps for fixed positive constants $C,d$. Thus query lengths and their number are polynomially bounded. The oracle supplies each membership bit at unit query cost; its own computation is not part of the reduction. Queries may depend on earlier answers, and answers may be negated. No randomness or advice is available.
--
--   Polynomial-time Turing equivalence means $L\leq_T^p\operatorname{CSP}(\Gamma)$ and $\operatorname{CSP}(\Gamma)\leq_T^p L$. The two programs and their constants may depend on $L,\Gamma$, but each works on every finite input. The quantifiers are $\forall L\in\mathrm{NP}\ \exists\tau,\Gamma,M_1,M_2,C_1,C_2,d_1,d_2$. No uniform algorithm turning an NP verifier into a template or into these reductions is requested. The source explicitly permits defining a fixed CSP without fixing an effective representation of its infinite template.
--
--   This is equivalence of computational problems, not equality of their input classes or their logical definitions. Turing equivalence is also weaker than requiring many-one reductions, which produce one target instance with the same membership answer. No additional hypothesis $\operatorname{CSP}(\Gamma)\in\mathrm{NP}$ is inserted: Turing equivalence to an NP language alone implies membership in $\mathrm{P}^{\mathrm{NP}}$, the class decided by polynomial-time machines with an NP oracle, rather than closure inside NP. The original question does not separately impose that extra condition. Trivial languages are included and cause no difficulty under Turing reductions.
--
--   Give a complete mathematically correct proof checked in Lean of the proposition or its logical negation. A positive answer must cover every language in NP and produce existence of a finite-signature omega-categorical template with both deterministic polynomial-time Turing reductions. A negative answer must establish a language in NP for which no permitted template has the required equivalence. Giving an arbitrary infinite template, only one reduction direction, a weaker oracle-complexity upper bound, or a representation for only NP-complete languages does not settle the question. No unproved complexity separation is assumed; conditional constructions or obstructions settle only their conditional statements.
-- source:
--   TCS-7116, Universal representation of NP by \(\omega\)-categorical CSPs, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7116. Manuel Bodirsky Constraint Satisfaction Problems with Infinite Templates, §6, Question 2, PDF p. 15; the following paragraph explicitly says no finite template representation is needed to define a fixed CSP. https://www.lix.polytechnique.fr/~bodirsky/publications/csp-survey.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Interactive.lean (TCS500.Full.D.omegaCSP).

import Definitions.hex_be.hex_0b.Def_TCS500_D_Interaction

theorem TCS500.Atlas.TCS7116 :
    TCS500.Full.D.omegaCSP := by sorry
