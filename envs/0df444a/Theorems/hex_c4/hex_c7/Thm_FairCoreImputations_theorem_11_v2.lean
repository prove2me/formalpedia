-- Prove2me | Theorems.hex_c4.hex_c7.Thm_FairCoreImputations_theorem_11_v2
-- name    : FairCoreImputations.theorem_11_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:24:38.158397+00:00
-- url     : https://prove2.me/theorems/c4c70c28-0e35-5fa5-bc46-3ee046144970
-- title:
--   Theorem 11 — the two-phase min-spread algorithm outputs a min-spread core imputation (corrected: α is the max-min profit of Definition 24; legitimate edges about to go under-tight, Step 2(a) first)
-- statement:
--   For every assignment game and every run of the min-spread algorithm of Section 10 (Phase 1: Algorithm 1 to the end of its first epoch; Phase 2: Algorithm 2 from the Phase 1 imputation, halting in Case 1 when an Active component would push a profit below $\alpha$, or in Case 2 at the end of its first epoch): the algorithm halts — there is no infinite run and every reachable state without a further step is a final state — and the imputation of every final state is a min-spread core imputation.
--
--   Here $\alpha$ is the max-min profit of Definition 24, $\alpha=\max_{p\in\mathrm{core}}\min_{q\in U_e\cup V_e}p(q)$ (the minimum over the essential agents), and Algorithms 1 and 2 are run as in the corrected Theorem 8: a tight subpar edge is legitimate when it is about to go under-tight (if its other endpoint lies in an Active component, the two components have min, resp. max, on opposite sides), and Step 2(a) is carried out before Steps 2(b) and 2(c).
--
--   Differences from the source:
--   - reading: 'the output of this algorithm' → no infinite run, every stuck reachable state is done, and every done state's imputation is min-spread; reason: the claim presupposes that the algorithm halts with an output
--   - reading: Phase 1 ends at the end of the first epoch; Phase 2 halts in Case 1 or Case 2 → also: Phase 1 ends if Algorithm 1 halts without an epoch end, and Phase 2 halts if Algorithm 2 halts first; reason: boundary conventions the paper does not discuss (no fundamental component: the core is one point); they give every run an output
--   - reading: Case 1: a component attempts to decrease the profit of a vertex below α → with no event pending, an Active essential vertex with decreasing profit has profit ≤ α; the clock stops there; reason: the attempt happens when the clock is about to move
--   - reading: the steps the pseudocode leaves open: the scope of the Step 2(d) cleanup, Min-Sub1's set S ('C_i has min in right(C_i)'), Min-Sub3 ('p together with the edge (i, j)', silent on the Frozen or Fully-Repaired component C′), and whether a legitimate edge may join a component to itself → the cleanup removes every subpar T-edge with an endpoint in Bin, S also contains descendants with min on both sides, Min-Sub3 also contains C′ (which keeps its status), and a legitimate edge joins two different components (FairCoreImputations.Algorithm, reused by Algorithm_v2); reason: these readings keep every Bin component a single fundamental component and keep Frozen components in Frozen (Figure 3, Section 7.4); a descendant with min on both sides left out of S would return to Bin and be reactivated and fully repaired at the same clock value, so no profit changes
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
--   - reading: 'At this stage, the clock Ω = α' (Phase 1) → the threshold of Case 1 is the α of Definition 24, not the clock value; reason: Case 1 is stated in terms of α, which Definition 24 defines as the max-min profit; the clock at the end of the first epoch exceeds it when a unique imputation component (Frozen from the start) holds an essential agent with a smaller fixed profit: w(u0,v0) = w(u0,v1) = 1, w(u1,v2) = 10, w(u1,v3) = 8, w(u2,v2) = 6, w(u2,v3) = 4 has α = 1 (u0 always gets 1), while from the core imputation with u1 = 6 the first epoch ends at Ω = 2
--   - reading: Definition 24, 'profit of a vertex' → of an essential vertex; reason: the spread (Definition 12) is taken over the essential players; the other vertices get 0 in every core imputation
--   - reading: Definition 20 (legitimate edge) → in addition, if the other endpoint j lies in an Active component C′, then C and C′ have min on opposite sides (the profit of j decreases too); reason: Section 7.2 ('edge (i, j) is declared legitimate when it is just about to go under-tight') and Section 7.3 item 1 ('it must be the case that C and C′ have min on opposite sides'); a tight edge between two Active components rotated the same way keeps constant slack and is not about to go under-tight
--   - reading: the order of the events of Step 2 → Step 2(a) is carried out first (Steps 2(b), 2(c) only when no Bin component has min(C) = Ω); Steps 2(b), 2(c) and simultaneous legitimate edges in any order; reason: the pseudocode order and the proof of Lemma 9 ('At each time Ω, each fundamental component C ∈ Bin satisfying min(C) = Ω is moved from Bin to Active'); Remark 1 grants an arbitrary order only to simultaneous legitimate edges; without it Step 2(c)(iii) can absorb a Bin component with min(C′) = Ω on the root's side, which Min-Sub1's 'both types' clause (Section 7.4) later declares fully repaired too early
--
--   **Formalization Note.** This statement supersedes `FairCoreImputations.theorem_11`, which was disproved: its transition system `MinSpreadStep` used the clock value at the end of Phase 1 as $\alpha$ (on the instance above Case 1 then halts at spread 5, while the minimum spread is 4) and ran on the first versions of Algorithms 1 and 2. The present statement uses `MinSpreadStep_v2` (definitions `FairCoreImputations_MinSpread_v2`, `FairCoreImputations_Algorithm_v2`).
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 11, p. 32 (PDF 33)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
import Definitions.hex_27.hex_d6.Def_FairCoreImputations_Algorithm
import Definitions.hex_42.hex_cf.Def_FairCoreImputations_Algorithm_v2
import Definitions.hex_10.hex_fd.Def_FairCoreImputations_MinSpread
import Definitions.hex_23.hex_0f.Def_FairCoreImputations_MinSpread_v2

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 11,
p. 32 (PDF 33): the output of the min-spread algorithm (Section 10) is a min-spread core
imputation.

**Formalization Note.** The algorithm is the transition system `MinSpreadStep_v2`: Phase 1 is
Algorithm 1 (`LeximinStep_v2`) to the end of its first epoch; Phase 2 is Algorithm 2
(`Step_v2 .down`) from the Phase 1 imputation with the Case 1 and Case 2 halting rules, where the
threshold `α` of Case 1 is the max-min profit of Definition 24 (`IsMaxMinProfit`). Every run from
every initial state of Algorithm 1 is covered. "The output" is read as: every run halts (no
infinite run, and a reachable state with no further step is `done`), and the imputation of every
reachable `done` state is a min-spread core imputation (Definition 12; not unique, Example 2).

This statement supersedes `FairCoreImputations.theorem_11`, whose transition system
`MinSpreadStep` took `α` to be the clock value at the end of Phase 1 (the two differ when a
unique imputation component contains an essential agent with a smaller profit) and ran on the
first versions of Algorithms 1 and 2. -/
theorem theorem_11_v2 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (σ0 : MSState U V) (h0 : IsMSInitial a σ0) :
    (¬ ∃ f : ℕ → MSState U V, f 0 = σ0 ∧ ∀ n, MinSpreadStep_v2 a (f n) (f (n + 1))) ∧
    (∀ σ, Relation.ReflTransGen (MinSpreadStep_v2 a) σ0 σ →
      (¬ ∃ σ', MinSpreadStep_v2 a σ σ') → σ.IsDone) ∧
    (∀ σ, Relation.ReflTransGen (MinSpreadStep_v2 a) σ0 σ → σ.IsDone →
      IsMinSpreadCore a σ.state.pay) := by sorry

end FairCoreImputations
