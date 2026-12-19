-- Prove2me | Theorems.hex_ad.hex_f5.Thm_FairCoreImputations_theorem_8_v2
-- name    : FairCoreImputations.theorem_8_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:20:54.439192+00:00
-- url     : https://prove2.me/theorems/adf58f78-67cc-5105-93d2-c74cb8b1b52d
-- title:
--   Theorem 8 — Algorithm 1 terminates with the leximin core imputation, its clock never raised past M/2 (corrected: by time max(Ω0, M/2); legitimate edges about to go under-tight, Step 2(a) first)
-- statement:
--   Let $M$ be the largest edge weight. For every assignment game and every initial state of Algorithm 1 (any initial core imputation; $\Omega_0$ = the minimum essential profit), over every run: (1) there is no infinite run; (2) the clock never exceeds $\max(\Omega_0, M/2)$; (3) if $H_0$ has a fundamental component, the clock never exceeds $M/2$; (4) every reachable state from which no step is possible has halted ($\mathrm{Bin}\cup\mathrm{Active}=\emptyset$) and its imputation is the leximin core imputation (Definition 11).
--
--   A run follows Step 2 of the pseudocode, with two points made explicit. A tight subpar edge $(i,j)$ with $i$ in an Active component $C$ is *legitimate* when it is about to go under-tight: $i$ lies on the side of $C$ whose profits decrease (Definition 20) and, if $j$ lies in an Active component $C'$, then $C$ and $C'$ have min on opposite sides. A Bin component with $\min(C)=\Omega$ is moved to Active (Step 2(a)) before Steps 2(b) and 2(c) are applied. Simultaneous legitimate edges (Remark 1), and Steps 2(b) and 2(c), may be handled in any order; the statement covers all these runs.
--
--   Differences from the source:
--   - correction: terminates by time M/2 → the clock stays ≤ max(Ω0, M/2), and ≤ M/2 when H0 has a fundamental component; reason: false as printed: Example 6's graph (edges (u1,v1), (u1,v2) of weight 100) has the unique core imputation (100, 0, 0), no fundamental component, Ω0 = 100 > M/2 = 50, and Algorithm 1 halts at once with Ω = 100; the proof's bound concerns the fundamental components, whose minimum profit is at most M/2, so the clock is never raised beyond M/2; excluded cases: none, the corrected bound covers every game (DISPROOF.md)
--   - reading: Algorithm 1 will terminate with a leximin core imputation → every run from every initial state (any initial core imputation, any order of simultaneous legitimate edges and of Steps 2(b), 2(c)) is finite, and every stuck reachable state is halted with the leximin core imputation; reason: Remark 1 allows any order for simultaneous legitimate edges; Step 1(a) any core imputation
--   - reading: the edgeless game → no initial state (IsInitial requires an essential agent attaining Ω0); reason: Step 1(e) is undefined without essential agents; the edgeless game is not a run of the algorithm
--   - encoding: the clock raised continuously → the discrete transition system LeximinStep_v2, the clock advanced by the gap to the next event; reason: the paper's own discretization in the proof of Theorem 9
--   - reading: the steps the pseudocode leaves open: the scope of the Step 2(d) cleanup, Min-Sub1's set S ('C_i has min in right(C_i)'), Min-Sub3 ('p together with the edge (i, j)', silent on the Frozen or Fully-Repaired component C′), and whether a legitimate edge may join a component to itself → the cleanup removes every subpar T-edge with an endpoint in Bin, S also contains descendants with min on both sides, Min-Sub3 also contains C′ (which keeps its status), and a legitimate edge joins two different components (FairCoreImputations.Algorithm, reused by Algorithm_v2); reason: these readings keep every Bin component a single fundamental component and keep Frozen components in Frozen (Figure 3, Section 7.4); a descendant with min on both sides left out of S would return to Bin and be reactivated and fully repaired at the same clock value, so no profit changes
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
--   - reading: Definition 20 (legitimate edge) → in addition, if the other endpoint j lies in an Active component C′, then C and C′ have min on opposite sides (the profit of j decreases too); reason: Section 7.2 ('edge (i, j) is declared legitimate when it is just about to go under-tight') and Section 7.3 item 1 ('it must be the case that C and C′ have min on opposite sides'); a tight edge between two Active components rotated the same way keeps constant slack and is not about to go under-tight
--   - reading: the order of the events of Step 2 → Step 2(a) is carried out first (Steps 2(b), 2(c) only when no Bin component has min(C) = Ω); Steps 2(b), 2(c) and simultaneous legitimate edges in any order; reason: the pseudocode order and the proof of Lemma 9 ('At each time Ω, each fundamental component C ∈ Bin satisfying min(C) = Ω is moved from Bin to Active'); Remark 1 grants an arbitrary order only to simultaneous legitimate edges; without it Step 2(c)(iii) can absorb a Bin component with min(C′) = Ω on the root's side, which Min-Sub1's 'both types' clause (Section 7.4) later declares fully repaired too early
--
--   **Formalization Note.** This statement supersedes `FairCoreImputations.theorem_8`, which was disproved: its transition system `LeximinStep` required the condition of Definition 20 only at the endpoint in $C$ and let Steps 2(a)–(c) fire in any order, so it contained runs that stop two Active components joined by an edge of constant slack (for $w(u_0v_0)=w(u_0v_1)=w(u_1v_0)=4$, from $(4,4;0,0)$ to the output $(4,4;0,0)$ instead of $(2,2;2,2)$). The present statement uses `LeximinStep_v2` (definition `FairCoreImputations_Algorithm_v2`); nothing else is changed.
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 8, p. 29 (PDF 30)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
import Definitions.hex_27.hex_d6.Def_FairCoreImputations_Algorithm
import Definitions.hex_42.hex_cf.Def_FairCoreImputations_Algorithm_v2

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 8,
p. 29 (PDF 30): let `M` denote the weight of a maximum weight edge in the given instance. Then
Algorithm 1 will terminate with a leximin core imputation by time `M/2` (corrected: by time
`max(Ω₀, M/2)`, which is `M/2` whenever `H₀` has a fundamental component).

**Formalization Note.** Algorithm 1 is the transition system `LeximinStep_v2` (Definitions
18–21, Steps 1–2 of the pseudocode with Min-Sub1/2/3, the Step 2(d) cleanup and the Remark 2
cascade). A tight subpar edge is legitimate when it is about to go under-tight (Definition 20
read with Sections 7.2 and 7.3: if its other endpoint lies in an `Active` component, the two
components have min on opposite sides), and Step 2(a) is carried out before Steps 2(b) and 2(c)
(pseudocode order, proof of Lemma 9). Every run of this system from every initial state is
covered: any initial core imputation, any order of simultaneous legitimate edges (Remark 1) and
of Steps 2(b) and 2(c). Conclusions: (1) there is no infinite run; (2) the clock never exceeds
`max(Ω₀, M/2)`, `Ω₀` its initial value (the minimum essential profit); (3) if `H₀` has a
fundamental component the clock never exceeds `M/2`; (4) a reachable state with no further step
has halted (`Bin ∪ Active = ∅`) and its imputation is the leximin core imputation
(Definition 11). Correction: as printed, "by time `M/2`" fails when every component of `H₀` is a
unique imputation component and the minimum essential profit exceeds `M/2` (Example 6's own
graph: edges `(u₁,v₁)`, `(u₁,v₂)` of weight 100, unique core imputation `(100, 0, 0)`, `Ω₀ = 100`,
`M/2 = 50`; the algorithm halts at once with `Ω = 100`); the clock is never raised beyond `M/2`.
An instance without edges has no initial state (Step 1(e) is undefined), so it is excluded by
`IsInitial`.

This statement supersedes `FairCoreImputations.theorem_8`, which used the first transition system
`LeximinStep`: there a tight edge between two `Active` components rotated the same way counted as
legitimate, and Steps 2(a)–(c) could fire in any order. -/
theorem theorem_8_v2 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (s0 : AlgState U V) (h0 : IsInitial .up a s0) :
    (¬ ∃ f : ℕ → AlgState U V, f 0 = s0 ∧ ∀ n, LeximinStep_v2 a (f n) (f (n + 1))) ∧
    (∀ s, Relation.ReflTransGen (LeximinStep_v2 a) s0 s →
      s.clock ≤ max s0.clock (maxEdgeWeight a / 2)) ∧
    ((∃ x, IsFundamentalComponent a (h0Component a x)) →
      ∀ s, Relation.ReflTransGen (LeximinStep_v2 a) s0 s → s.clock ≤ maxEdgeWeight a / 2) ∧
    (∀ s, Relation.ReflTransGen (LeximinStep_v2 a) s0 s → (¬ ∃ s', LeximinStep_v2 a s s') →
      Halted s ∧ IsLeximinCore a s.pay) := by sorry

end FairCoreImputations
