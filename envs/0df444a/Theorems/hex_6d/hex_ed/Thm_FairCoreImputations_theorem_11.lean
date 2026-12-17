-- Prove2me | Theorems.hex_6d.hex_ed.Thm_FairCoreImputations_theorem_11
-- name    : FairCoreImputations.theorem_11
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:56:43.564509+00:00
-- url     : https://prove2.me/theorems/6ded862b-c184-545d-b778-d63efc3bc439
-- title:
--   Theorem 11 — the two-phase min-spread algorithm outputs a min-spread core imputation
-- statement:
--   For every assignment game and every run of the min-spread algorithm of Section 10 (Phase 1: Algorithm 1 to the end of its first epoch, clock value $\alpha$; Phase 2: Algorithm 2 from the Phase 1 imputation, halting in Case 1 when an Active component would push a profit below $\alpha$, or in Case 2 at the end of its first epoch): the algorithm halts — there is no infinite run and every reachable state without a further step is a final state — and the imputation of every final state is a min-spread core imputation.
--
--   Differences from the source:
--   - reading: 'the output of this algorithm' → no infinite run, every stuck reachable state is done, and every done state's imputation is min-spread; reason: the claim presupposes that the algorithm halts with an output
--   - reading: Phase 1 ends at the end of the first epoch; Phase 2 halts in Case 1 or Case 2 → also: Phase 1 ends if Algorithm 1 halts without an epoch end, and Phase 2 halts if Algorithm 2 halts first; reason: boundary conventions the paper does not discuss (no fundamental component: the core is one point); they give every run an output
--   - reading: Case 1: a component attempts to decrease the profit of a vertex below α → with no event pending, an Active essential vertex with decreasing profit has profit ≤ α; the clock stops there; reason: the attempt happens when the clock is about to move
--   - reading: the steps the pseudocode leaves open: the scope of the Step 2(d) cleanup, Min-Sub1's set S ('C_i has min in right(C_i)'), Min-Sub3 ('p together with the edge (i, j)', silent on the Frozen or Fully-Repaired component C′), and whether a legitimate edge may join a component to itself → the cleanup removes every subpar T-edge with an endpoint in Bin, S also contains descendants with min on both sides, Min-Sub3 also contains C′ (which keeps its status), and a legitimate edge joins two different components (FairCoreImputations.Algorithm); reason: these readings keep every Bin component a single fundamental component and keep Frozen components in Frozen (Figure 3, Section 7.4); a descendant with min on both sides left out of S would return to Bin and be reactivated and fully repaired at the same clock value, so no profit changes
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 11, p. 32 (PDF 33)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
import Definitions.hex_27.hex_d6.Def_FairCoreImputations_Algorithm
import Definitions.hex_10.hex_fd.Def_FairCoreImputations_MinSpread

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 11,
p. 32 (PDF 33): the output of the min-spread algorithm (Section 10) is a min-spread core
imputation.

**Formalization Note.** The algorithm is the transition system `MinSpreadStep` (Phase 1 =
Algorithm 1 to the end of its first epoch, Phase 2 = Algorithm 2 from the Phase 1 imputation with
the Case 1 and Case 2 halting rules); every run from every initial state of Algorithm 1 is
covered. "The output" is read as: every run halts (no infinite run, and a reachable state with
no further step is `done`), and the imputation of every reachable `done` state is a min-spread
core imputation (Definition 12; not unique, Example 2). -/
theorem theorem_11 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (σ0 : MSState U V) (h0 : IsMSInitial a σ0) :
    (¬ ∃ f : ℕ → MSState U V, f 0 = σ0 ∧ ∀ n, MinSpreadStep a (f n) (f (n + 1))) ∧
    (∀ σ, Relation.ReflTransGen (MinSpreadStep a) σ0 σ → (¬ ∃ σ', MinSpreadStep a σ σ') →
      σ.IsDone) ∧
    (∀ σ, Relation.ReflTransGen (MinSpreadStep a) σ0 σ → σ.IsDone →
      IsMinSpreadCore a σ.state.pay) := by sorry

end FairCoreImputations
