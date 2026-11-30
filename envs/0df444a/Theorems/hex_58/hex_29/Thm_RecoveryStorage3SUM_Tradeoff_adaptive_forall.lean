-- Prove2me | Theorems.hex_58.hex_29.Thm_RecoveryStorage3SUM_Tradeoff_adaptive_forall
-- name    : RecoveryStorage3SUM.Tradeoff.adaptive_forall
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:36.380133+00:00
-- url     : https://prove2.me/theorems/582962dd-888e-45c9-89d2-b75806e969b4
-- title:
--   Section 5.2: a forall guarantee survives adaptive queries
-- statement:
--   Adaptive queries, Section 5.2 (failure and adaptive queries), p.14.
--
--   After a successful preprocessing the data structure behaves deterministically: for the stored state $s$, the answer to a query $q$ is a fixed function $\mathrm{answer}(s,q)$. Suppose that every possible query is answered correctly on $s$ (the "forall" guarantee given by Corollary 4.11 and Claim 4.9):
--
--   $$\forall q:\ \mathrm{correct}\bigl(q,\mathrm{answer}(s,q)\bigr).$$
--
--   Let $\sigma$ be any adaptive strategy, which picks the next query as a function of the history of earlier queries and answers. Define the histories $h_0=[\,]$ and $h_{k+1}=h_k\cdot\bigl(\sigma(h_k),\mathrm{answer}(s,\sigma(h_k))\bigr)$. Then for every $k$, the $k$-th query $q_k=\sigma(h_k)$ is answered correctly:
--
--   $$\mathrm{correct}\bigl(q_k,\mathrm{answer}(s,q_k)\bigr).$$
--
--   Hence the guarantees hold for all queries simultaneously and are unaffected by how the queries are chosen, in particular adaptively as a function of earlier answers. This is the property that distinguishes the construction from prior "foreach" data structures.
--
--   **Formalization Note** The history after $k$ rounds is built by `List.foldl` over `List.range k`; the types of states, queries and answers are arbitrary.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.2 (failure and adaptive queries), p.14; Introduction p.2 (forall guarantee)

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.2, p.14: once preprocessing has produced a state `s` on which every possible query is
answered correctly ("forall" guarantee), every query sequence chosen adaptively by a strategy `σ`
(the next query is any function of the earlier queries and answers) is answered correctly. -/
theorem adaptive_forall {S Q A : Type} (s : S) (answer : S → Q → A) (correct : Q → A → Prop)
    (hall : ∀ q, correct q (answer s q)) (σ : List (Q × A) → Q) :
    ∀ k : ℕ, correct (σ ((List.range k).foldl
        (fun h _ => h ++ [(σ h, answer s (σ h))]) []))
      (answer s (σ ((List.range k).foldl (fun h _ => h ++ [(σ h, answer s (σ h))]) []))) := by sorry

end RecoveryStorage3SUM.Tradeoff
