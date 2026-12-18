-- Prove2me | Theorems.hex_cb.hex_4c.Thm_WaterFillingMinimax_lemma_2
-- name    : WaterFillingMinimax.lemma_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:26:24.953488+00:00
-- url     : https://prove2.me/theorems/cb4c11b4-b692-590c-afd4-82cb6b17b7da
-- title:
--   Lemma 2 — policy deviation via Algorithm 2 (corrected: $S_1=\tilde N_1$)
-- statement:
--   Let $\mathcal A$ be a (possibly randomized) policy and $\tilde E\in\mathcal E^{\mathrm{nest}}_{n,m,q}$ a nested sequence. Run Algorithm 2 from $S_1=\{i:\tilde\mu_i\ge1\}$, the offline nodes with a neighbour in $\tilde E$. Then:
--   1. Algorithm 2 has an output;
--   2. every output $E'$ satisfies $E'\in\mathcal E^{\mathrm{nest}}_{n,m,q}$, $\mathrm{WF}(\tilde E)\preceq\mathbb E[\mathcal A(E')]$ and $\mathrm{OPT}(\tilde E)\sim\mathrm{OPT}(E')$.
--
--   Differences from the source:
--   - correction: Algorithm 2 initializes S_1 = [n] → S_1 = Ñ_1 = {i | μ̃_i ≥ 1}; reason: false as printed when an offline node has no neighbour: n = 2, m = 1, q = 1, Ẽ = (({1},1)) gives E' = (({1,2},1)), and for A = WF, E[A(E')] = (1/2,1/2) does not majorize WF(Ẽ) = (1,0) and OPT(E') = (1/2,1/2) ≁ OPT(Ẽ) = (1,0); identical to the printed algorithm when every offline node has a neighbour; the proof (p. 18) relabels Ẽ and needs isolated nodes to stay isolated (DISPROOF.md)
--   - generalization: Ẽ transformed via Algorithm 2 (ties 'arbitrary') → existence of an output and the conclusion for every output of the relation IsAlg2Output (every admissible tie-breaking); reason: stronger than fixing one tie-breaking rule; specializes to any fixed rule
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
--   - encoding: E ∈ E_{n,m,q}: N_t ⊆ [n], q_t > 0, Σ_t q_t = q → InSeqClass: additionally N_t ≠ ∅; reason: Δ(N_t, q_t) = ∅ when N_t = ∅ and q_t > 0, so such a node is unplayable (Observation 1 assumes N ≠ ∅); excludes no playable sequence
--   - encoding: (possibly randomized) allocation policy A, E[·] over its randomness → probability space (Ω, μ) with a deterministic non-anticipating policy A ω for each ω and ω ↦ A_ω(E) measurable for every E (IsRandPolicy); E[·] is the Bochner integral; reason: a mixed policy; behavioural randomization is equivalent; measurability makes E[A(E)] defined
--   - encoding: a policy maps the current node and the history of arrivals and decisions to a feasible allocation → PolicyFn n = History n → Request n → ℝⁿ with IsPolicy: the allocation is in Δ(N, q) for every playable request after every history; reason: non-anticipating by construction; requiring feasibility also after unreachable histories loses no policy (extend it arbitrarily feasibly)
--   - encoding: majorization x ⪯ y on ℝⁿ_{≥0} (Definition 2) → published RetailVariety.Fashion.Majorized x y on ℝⁿ (sorting permutations, equal totals, top-k sums); reason: Definition 2 verbatim on ℝⁿ; every compared vector here is a nonnegative load vector
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Lemma 2, p. 9

import Mathlib
import Definitions.hex_1a.hex_6d.Def_WaterFillingMinimax_Algorithms

open Finset MeasureTheory RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Lemma 2** (Policy Deviation; Banerjee, Deo-Campo Vuong and Kleinberg, *Water-Filling is
Universally Minimax Optimal*, arXiv:2603.26893v1, Lemma 2, p. 9; Algorithm 2, p. 18), with the
boundary repair `S_1 = Ñ_1` (corrected). For any (possibly randomized) policy `A` and nested
sequence `Ẽ ∈ E^nest_{n,m,q}`, Algorithm 2 transforms `Ẽ` into a nested sequence
`E' ∈ E^nest_{n,m,q}` with `WF(Ẽ) ⪯ E[A(E')]` and `OPT(Ẽ) ∼ OPT(E')`.

Formalization Note (correction): Algorithm 2 is run with `S_1 = Ñ_1 = {i | μ̃_i ≥ 1}` instead of
the printed `S_1 = [n]`. The printed version fails when some offline node has no neighbour in `Ẽ`:
for `n = 2, m = 1, q = 1, Ẽ = (({1}, 1))` it outputs `E' = (({1, 2}, 1))`, and for `A = WF`,
`E[A(E')] = (1/2, 1/2)` does not majorize `WF(Ẽ) = (1, 0)` and `OPT(E') = (1/2, 1/2) ≁ (1, 0)`.
The two versions coincide whenever every offline node has a neighbour. Algorithm 2 is the
relation `IsAlg2Output` (every admissible tie-breaking); the first conclusion says an output
exists, the second that every output has the stated properties. The randomized policy is a
probability space with a measurable family of deterministic non-anticipating policies. -/
theorem lemma_2 {n m : ℕ} {q : ℝ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Ω → PolicyFn n) (hA : IsRandPolicy μ A)
    (Et : Fin m → Request n) (hEt : Et ∈ nestClass n m q) :
    (∃ E' : Fin m → Request n, IsAlg2Output μ A Et E') ∧
    ∀ E' : Fin m → Request n, IsAlg2Output μ A Et E' →
      E' ∈ nestClass n m q ∧ Majorized (WF Et) (expLoad μ A E') ∧ MajEquiv (OPT Et) (OPT E') := by sorry

end WaterFillingMinimax
