-- Prove2me | Theorems.hex_ad.hex_c7.Thm_P06GroupedStar_one_block_shortcut_exact_degree
-- name    : P06GroupedStar.one_block_shortcut_exact_degree
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-02T13:32:08.524446+00:00
-- url     : https://prove2.me/theorems/adc79967-2e80-51da-a635-98c65cc86678
-- title:
--   One arbitrary block implication suffices for exact grouped-star IPS degree
-- statement:
--   Let $m\ge1$ positions form $k\ge1$ arbitrary nonempty contiguous blocks in the grouped-star CNF encoding over $\mathbb F_2$. Retain its Boolean axioms, unit, branch clauses, forbidden prefix tuples, and both fallback clauses. Let $q_j$ be the last prefix variable of block $j$. For a nonempty subset $S$ of block ends, add exactly one independent placeholder for each implication $\neg x\lor q_j$ with $j\in S$, whose violation polynomial is $x(1+q_j)$.
--
--   The minimum joint total degree before substituting the generators is
--
--   $$\min\{\deg_{X,Z} C : C(X,0)=0,\ C(X,F_{\rm aug}(X))=1\}=k.$$
--
--   The lower bound ranges over all certificate polynomials, without a linearity assumption. A certificate of this exact degree exists that is linear in its placeholders and computed by a division-free arithmetic circuit with at most $A(m+1)$ gates for a universal constant $A$. The identities are formal polynomial identities, not just identities on Boolean inputs.
--
--   In particular, a single chosen block suffices regardless of its length. This concerns a change to this particular encoding, not a general bound on IPS proofs of arbitrary CNFs.
-- source:
--   P06, One shortcut suffices, §§2–4 (fixed manuscript 450fed67876fe5e2a19b4e963db731892ec03dc6); unaugmented reference: https://prove2.me/theorems/2582c176-d133-5108-9053-40c27336a697

import Definitions.hex_f9.hex_ea.Def_GroupedStarNonemptyShortcut

theorem P06GroupedStar.one_block_shortcut_exact_degree : P06GroupedStar.Shortcut.ExactTarget := by sorry
