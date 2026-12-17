-- Prove2me | Theorems.hex_4d.hex_8d.Thm_FairCoreImputations_lemma_12
-- name    : FairCoreImputations.lemma_12
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:47:25.156582+00:00
-- url     : https://prove2.me/theorems/4d8d7715-849c-59a2-a33d-b3adc1b6e309
-- title:
--   Lemma 12 — after each cascade the settled profits are the leximin core imputation of H_t
-- statement:
--   In every run of Algorithm 1 (any initial core imputation, any order of simultaneous events), at every reachable state in which no event of Step 2(a)–(c) is pending — the moment the clock is about to move, after the Remark 2 cascade, or the halted state — the profits of the vertices of $W_t$ (those in Frozen ∪ Fully-Repaired) form the leximin core imputation of the induced game $H_t=H(W_t)$.
--
--   Differences from the source:
--   - reading: at any time t, at the moment Ω is just about to be increased → every reachable state with no enabled event of Step 2(a)–(c); reason: after the Remark 2 cascade no event is pending; the halted state is included
--   - encoding: the continuous run of Algorithm 1 → the discrete transition system LeximinStep; reason: the clock is advanced by the gap to the next event, as in the proof of Theorem 9
--   - reading: the steps the pseudocode leaves open: the scope of the Step 2(d) cleanup, Min-Sub1's set S ('C_i has min in right(C_i)'), Min-Sub3 ('p together with the edge (i, j)', silent on the Frozen or Fully-Repaired component C′), and whether a legitimate edge may join a component to itself → the cleanup removes every subpar T-edge with an endpoint in Bin, S also contains descendants with min on both sides, Min-Sub3 also contains C′ (which keeps its status), and a legitimate edge joins two different components (FairCoreImputations.Algorithm); reason: these readings keep every Bin component a single fundamental component and keep Frozen components in Frozen (Figure 3, Section 7.4); a descendant with min on both sides left out of S would return to Bin and be reactivated and fully repaired at the same clock value, so no profit changes
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Lemma 12, p. 29 (PDF 30)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
import Definitions.hex_27.hex_d6.Def_FairCoreImputations_Algorithm

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Lemma 12,
p. 29 (PDF 30): at any time of a run of Algorithm 1, once the cascade of Remark 2 has been
executed, the profit shares of the vertices of `W_t` (the components in
`Frozen ∪ Fully-Repaired`) form the leximin core imputation for the induced graph `H_t`.

**Formalization Note.** A run is any sequence of `LeximinStep`s from any initial state (any
initial core imputation, any order of simultaneous events). "The moment when `Ω` is just about to
be increased, i.e. the cascade of events described in Remark 2 have all been executed" is a
reachable state in which no event of Step 2(a)–(c) is enabled; this includes the halted state.
`H_t` is the assignment game `restrictGame a W_t` and its leximin core imputation is
Definition 11 for that game (its own essential agents). -/
theorem lemma_12 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (s0 s : AlgState U V) (h0 : IsInitial .up a s0)
    (hr : Relation.ReflTransGen (LeximinStep a) s0 s) (hq : ¬ AnyEvent .up a s) :
    IsLeximinCore (restrictGame a (settled s)) (restrictPayoff s.pay (settled s)) := by sorry

end FairCoreImputations
