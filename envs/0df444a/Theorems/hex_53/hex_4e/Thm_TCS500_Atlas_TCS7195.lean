-- Prove2me | Theorems.hex_53.hex_4e.Thm_TCS500_Atlas_TCS7195
-- name    : TCS500.Atlas.TCS7195
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:38.770717+00:00
-- url     : https://prove2.me/theorems/534ef70e-dc26-5a74-bd29-a395714f826d
-- title:
--   A logic capturing polynomial time (TCS-7195)
-- statement:
--   Does there exist a logic L with decidable syntax and isomorphism-invariant semantics on finite relational structures such that its sentences define exactly the polynomial-time decidable Boolean properties, and an effective compiler maps each sentence to a correct polynomial-time evaluation algorithm with a polynomial running-time bound?
--
--   A finite relational vocabulary $\tau$ lists finitely many relation symbols with fixed positive arities. A finite $\tau$-structure A has a nonempty finite domain and interprets each r-ary symbol as a subset of $A^{r}$. An isomorphism is a bijection between domains that preserves and reflects every relation. For computation, label the n domain elements by $[n]$ and encode the domain explicitly together with all relation tables in binary. Different labelings of the same abstract structure are permitted; the input supplies no distinguished order relation. A Boolean property is an isomorphism-closed class of structures of one vocabulary. It is in PTIME when one deterministic Turing machine decides membership for every encoding in time polynomial in its length. The logic has a decidable set of finite binary sentence encodings with their vocabularies. Each sentence $\varphi$ has a truth value $A\models \varphi$ invariant under isomorphism. One total computable compiler, given a valid $(\tau ,\varphi )$, outputs a deterministic machine $M_{\varphi}$ and integers $C_{\varphi},k_{\varphi}\ge 1$ such that $M_{\varphi}$ decides $A\models \varphi$ in at most $C_{\varphi}(N+1)^{k_{\varphi}}$ steps on every valid input structure encoding of length N. Finally, for every finite $\tau$ and every PTIME Boolean property Q of $\tau$-structures, some fixed $\tau$-sentence $\varphi$ satisfies $A\models \varphi$ exactly when $A\in Q$ for all finite A. Neither sentence construction from an arbitrary machine nor polynomial-time compilation is required. The exponent may depend on the sentence. No uniform polynomial bound for the combined input $(\varphi ,A)$ is imposed. The same syntax and compiler must work across vocabularies; no oracle, advice or externally chosen ordering is supplied to the semantics.
--
--   A positive resolution gives a formalism satisfying decidable syntax, invariant semantics, effective polynomial-time compilation and expressive completeness for every finite relational vocabulary. A negative resolution proves that no formalism can satisfy all these requirements. Failure of one named logic, capture on a restricted class of structures, or capture with an additional input order does not decide general existence.
-- source:
--   TCS-7195, A logic capturing polynomial time, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7195. Martin Grohe The Quest for a Logic Capturing PTIME, LICS 2008, pp. 267–271. Conference abstract and bibliographic record checked; full 2008 PDF could not be fetched. Precise formulation checked in the author’s 2015 survey with Grädel and Pago’s 2025 lectures. https://doi.org/10.1109/LICS.2008.11. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Models.lean (AtlasA.TCS7195).

import Definitions.hex_f6.hex_e0.Def_TCS500_A_Transducers

theorem TCS500.Atlas.TCS7195 :
    AtlasA.TCS7195 := by sorry
