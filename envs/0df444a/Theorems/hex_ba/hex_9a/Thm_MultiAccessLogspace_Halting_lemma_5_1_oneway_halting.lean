-- Prove2me | Theorems.hex_ba.hex_9a.Thm_MultiAccessLogspace_Halting_lemma_5_1_oneway_halting
-- name    : MultiAccessLogspace.Halting.lemma_5_1_oneway_halting
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:41:51.821108+00:00
-- url     : https://prove2.me/theorems/ba9ac95b-582d-41e1-83e4-7b6c309238bc
-- title:
--   An always-halting one-way automaton halts within $|Q|$ steps
-- statement:
--   This is the pigeonhole step in the proof of Lemma 5.1: a deterministic one-way automaton with $q'$ states that always halts must halt within $q'$ steps.
--
--   Let $Q$ be a finite set of states, $q_0\in Q$ a start state, $\delta:Q\times\{0,1\}\to Q$ a transition function, and $H\subseteq Q$ a set of halting states. For an infinite input $\omega\in\{0,1\}^{\mathbb N}$, the run is the sequence
--
--   $$
--   s_0=q_0,\qquad s_{t+1}=\delta(s_t,\omega_t).
--   $$
--
--   Suppose that on every input the run eventually enters $H$. Then on every input it enters $H$ at some time $t\le |Q|$.
--
--   In the source this is combined with the simulation of two-way automata by one-way automata [Rab57; She59] to show that a halting log-space machine reads at most $2^{\mathrm{poly}(n)}$ cells of its random tape.
--
--   **Formalization Note** The run is given as any sequence $s$ satisfying the recurrence, which determines it uniquely; halting means reaching a state in $H$.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 5.1, proof of Lemma 5.1 (PDF p. 10): "a q'-state deterministic one-way automaton that always halts must halt within q' steps"

import Mathlib

namespace MultiAccessLogspace.Halting

theorem lemma_5_1_oneway_halting {Q : Type} [Fintype Q] (δ : Q → Bool → Q) (q₀ : Q) (H : Set Q)
    (hhalt : ∀ (ω : ℕ → Bool) (s : ℕ → Q), s 0 = q₀ → (∀ t, s (t + 1) = δ (s t) (ω t)) →
      ∃ t, s t ∈ H) :
    ∀ (ω : ℕ → Bool) (s : ℕ → Q), s 0 = q₀ → (∀ t, s (t + 1) = δ (s t) (ω t)) →
      ∃ t ≤ Fintype.card Q, s t ∈ H := by sorry

end MultiAccessLogspace.Halting
