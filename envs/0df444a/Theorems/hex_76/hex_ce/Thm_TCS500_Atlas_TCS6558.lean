-- Prove2me | Theorems.hex_76.hex_ce.Thm_TCS500_Atlas_TCS6558
-- name    : TCS500.Atlas.TCS6558
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:41:21.913313+00:00
-- url     : https://prove2.me/theorems/76ceae6a-eb8b-52da-be11-bac9fd8c56ca
-- title:
--   Černý conjecture (TCS-6558)
-- statement:
--   Does every synchronizing complete deterministic finite automaton with $n\ge1$ states have a reset word of length at most $(n-1)^2$? The statement quantifies over all finite nonempty alphabets. A reset word sends every possible initial state to the same state, under the transition model below.
--
--   An automaton is a finite transition system $A=(Q,\Sigma,\delta)$, where $|Q|=n\ge1$, $\Sigma$ is a finite nonempty alphabet and $\delta:Q\times\Sigma\to Q$ is total. Extend it to words by $\delta(q,\epsilon)=q$ and $\delta(q,wa)=\delta(\delta(q,w),a)$. A word $w$ is a reset word if $|\{\delta(q,w):q\in Q\}|=1$; its length is its number of letters. Synchronizing means that at least one reset word exists. Its final state is not prescribed. Initial and accepting states play no role, and the empty word handles $n=1$. There is no strong-connectivity, fixed-alphabet or other structural promise. Partial or nondeterministic automata, and synchronization of only a prescribed subset of states, are different models. No time bound for constructing the word is imposed. In the context, $T(n)$ denotes the maximum shortest-reset-word length over all such synchronizing automata with $n$ states; duplicate letter transformations can be removed, so this maximum exists.
--
--   Prove in Lean that every synchronizing $n$-state automaton has a reset word of length at most $(n-1)^2$, or exhibit a synchronizing automaton and prove that every word up to that length fails to reset it.
-- source:
--   TCS-6558, Černý conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6558. Marek Szykuła Synchronizing Automata: Open Problems, 25 August 2026; AFL 2026, EPTCS 451, 33–47; §§1.1, 2.1 and 2.6; Conjecture 1; DOI 10.4204/EPTCS.451.3 https://arxiv.org/abs/2608.24245. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Cerny/Statement.lean (TCS500.Cerny.Statement). TCS500, TCS-6558, Černý conjecture, https://vaclavrozhon.github.io/atlas/index.html#TCS-6558. Automaton definitions from the Prove2Me mission for Ryzhikov–Szykuła, §2, pp. 2–3, https://prove2.me/theorems/eb0e642b-e332-462b-b5e3-06d5cf5bba6f.

import Definitions.hex_eb.hex_0e.Def_SyncPrefix_Huffman_Automata

theorem TCS500.Atlas.TCS6558 :
    ∀ (n k : Nat), 0 < n → 0 < k → ∀ step : Fin n → Fin k → Fin n,
      SyncPrefix.Huffman.IsSynchronizing step →
      ∃ w : List (Fin k), w.length ≤ (n - 1) ^ 2 ∧ SyncPrefix.Huffman.IsSyncWord step w := by sorry
