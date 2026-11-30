-- Prove2me | Theorems.hex_6e.hex_23.Thm_MultiAccessLogspace_Halting_lemma_5_1_visits_per_cell
-- name    : MultiAccessLogspace.Halting.lemma_5_1_visits_per_cell
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:44:06.166361+00:00
-- url     : https://prove2.me/theorems/6e23a4a4-f803-5eea-914e-401ea81663ab
-- title:
--   A halting run visits each random cell at most $|I|$ times
-- statement:
--   This is the last step of the time bound in the proof of Lemma 5.1: a halting deterministic machine visits each cell of its random tape at most as many times as it has internal configurations.
--
--   Model a deterministic machine run on a fixed input and random tape as follows. A configuration is a pair $(i,h)$ of an *internal configuration* $i$ from a finite set $I$ (state, input-head position, work tape and work head) and a random-head position $h\in\mathbb N$. Let $\mathrm{step}$ be the one-step transition, $c_0$ the initial configuration, and $c_t=\mathrm{step}^t(c_0)$ the configuration at time $t$. Suppose the run first enters a halting set $H$ at time $T$, so $c_T\in H$ and $c_t\notin H$ for $t<T$. Then for every cell $m$,
--
--   $$
--   \#\{\,t<T:\ \text{the random head is at } m \text{ at time } t\,\}\ \le\ |I|.
--   $$
--
--   In the source, $|I|=\mathrm{poly}(n)$ for a log-space machine. Combined with the bound of $2^{\mathrm{poly}(n)}$ visited random cells, this gives the time bound $2^{\mathrm{poly}(n)}\cdot\mathrm{poly}(n)=2^{\mathrm{poly}(n)}$.
--
--   **Formalization Note** The machine is abstracted as an arbitrary function on $I\times\mathbb N$ (the random tape is fixed and folded into it); $T$ is the first time the run lies in $H$.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 5.1, proof of Lemma 5.1 (PDF p. 10): "M0 can only visit each cell of the random tape at most poly(n) times, because otherwise, by another application of the pigeonhole principle, M0 would repeat a configuration and get stuck in an infinite loop"

import Mathlib

namespace MultiAccessLogspace.Halting

theorem lemma_5_1_visits_per_cell {I : Type} [Fintype I] (step : I × ℕ → I × ℕ) (c₀ : I × ℕ)
    (H : Set (I × ℕ)) (T : ℕ) (hT : step^[T] c₀ ∈ H) (hfirst : ∀ t < T, step^[t] c₀ ∉ H) (m : ℕ) :
    ((Finset.range T).filter (fun t => (step^[t] c₀).2 = m)).card ≤ Fintype.card I := by sorry

end MultiAccessLogspace.Halting
