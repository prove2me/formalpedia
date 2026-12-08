-- Prove2me | Theorems.hex_82.hex_4a.Thm_TCS500_Atlas_TCS6641
-- name    : TCS500.Atlas.TCS6641
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:41.973412+00:00
-- url     : https://prove2.me/theorems/824acda3-0075-50b1-a42e-0d9edc758831
-- title:
--   Word problem for one-relation monoids (TCS-6641)
-- statement:
--   Is the uniform word problem for ordinary one-relation monoids decidable? Does there exist one deterministic Turing machine which, given any finite alphabet $A$ and four finite words $u,v,s,t\in A^*$, always halts and decides whether $s$ and $t$ represent the same element of the monoid $\langle A\mid u=v\rangle$? The presentation and the word pair are all parts of the input; no running-time bound is prescribed.
--
--   The free monoid $A^*$ consists of all finite literal strings over $A$, including the empty word $\varepsilon$, with concatenation as multiplication and $\varepsilon$ as identity. The monoid $\langle A\mid u=v\rangle$ is the quotient $A^*/{\equiv}$, where $\equiv$ is the least equivalence relation containing $u\equiv v$ and satisfying $p\equiv q\Rightarrow xpy\equiv xqy$ for all words $x,y$. Equivalently, $s\equiv t$ if and only if some finite sequence $s=w_0,w_1,\ldots,w_k=t$ exists in which every adjacent pair is $(xuy,xvy)$ or $(xvy,xuy)$ for some $x,y\in A^*$. A zero-step sequence is allowed.
--
--   The four words are fully supplied literal strings, not variables to be instantiated by unknown strings. The two relation sides and the tested words may be empty. Replacing an empty side means inserting the other side at a gap in the current finite word. The relation may have equal sides and may preserve or change length. The alphabet itself may be empty, in which case every word is empty. There are no inverse symbols with automatic cancellation, group axioms, cancellation laws or commutativity laws beyond consequences of the single stated monoid relation.
--
--   The input explicitly gives an integer alphabet size $a\ge0$, identifies $A$ with $\{1,\ldots,a\}$, and lists all four words with binary letter indices and lengths. This is finite ordinary string input, with malformed encodings rejectable. One ordinary deterministic program must give exact YES/NO answers for all valid presentations and all pairs, terminating on both answers. It receives no oracle, nonuniform advice, random coins or unbounded precomputed data for a presentation. No numerical approximation arises. This is uniform decidability across presentations; a separate non-effectively chosen algorithm for each fixed presentation has different quantifiers.
--
--   Provide a complete Lean proof that the displayed language of presentation-and-word-pair instances is decidable by a total computable function, or a proof of its undecidability. A positive proof must formalize finite words, the single-relation contextual congruence, finite encoding and a uniform algorithm whose termination and both correctness directions hold for all allowed empty and nonempty inputs. A negative reduction must stay inside ordinary one-relation monoids and preserve equality in both directions. A single fixed one-relation monoid with undecidable word problem suffices for a negative answer but is stronger than necessary to refute uniform decidability. A semidecision procedure that halts only on equal words, an unproved termination claim, an exponential derivation-length lower bound, or a negative theorem for inverse monoids, submonoid membership or equations with unknowns does not by itself settle the target. No Lean resolution is asserted by this review.
-- source:
--   TCS-6641, Word problem for one-relation monoids, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6641. Carl-Fredrik Nyberg-Brodda The word problem for one-relation monoids: a survey, Published 10 August; Semigroup Forum 103, 297–355; definitions, classical positive cases, compression and Adian’s procedure; read together with the 2022 correction; inherited source https://link.springer.com/article/10.1007/s00233-021-10216-8. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Arithmetic.lean (TCS500.Full.D.monoidWord).

import Definitions.hex_72.hex_be.Def_TCS500_D_Foundations

theorem TCS500.Atlas.TCS6641 :
    TCS500.Full.D.monoidWord := by sorry
