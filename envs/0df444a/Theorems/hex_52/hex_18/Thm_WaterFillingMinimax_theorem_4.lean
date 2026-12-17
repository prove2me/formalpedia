-- Prove2me | Theorems.hex_52.hex_18.Thm_WaterFillingMinimax_theorem_4
-- name    : WaterFillingMinimax.theorem_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:37:49.595264+00:00
-- url     : https://prove2.me/theorems/5218c429-8eca-50e1-a0ea-42df424c6cf0
-- title:
--   Theorem 4 — adaptive majorization minimality of water-filling
-- statement:
--   Fix $n,m$ and $q>0$. Let $\mathcal A$ be a (possibly randomized) allocation policy and $E\in\mathcal E_{n,m,q}$ an oblivious request sequence. Then there is an adaptive request sequence $E'\in\mathcal E_{n,m,q}$ such that, for every realization of $\mathcal A$'s randomness, $\mathrm{WF}(E)\preceq\mathcal A(E')$ and $\mathrm{OPT}(\mathcal A,E')\preceq\mathrm{OPT}(\mathrm{WF},E)$.
--
--   Differences from the source:
--   - reading: WF(E) ⪯ WF(A(E')) → WF(E) ⪯ A(E') (the realized load of A ω); reason: typo: WF(A(E')) is not defined; the proof (p. 26) and Lemma 4 compare WF(E) with A(E')
--   - generalization: with probability 1 → for every ω; reason: the composed argument is pathwise; implies the almost-sure statement
--   - encoding: OPT(WF, E) for the oblivious E → OPT E; reason: WF is deterministic and E oblivious (Fact 3)
--   - reading: an adaptive request sequence E' (implicitly in E_{n,m,q}) → adv with InAdaptClass m q adv (playable requests summing to q against every feasible play); reason: Corollary 4 needs E' in E_{n,m,q}; the policy-independent class is the stronger reading
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
--   - encoding: E ∈ E_{n,m,q}: N_t ⊆ [n], q_t > 0, Σ_t q_t = q → InSeqClass: additionally N_t ≠ ∅; reason: Δ(N_t, q_t) = ∅ when N_t = ∅ and q_t > 0, so such a node is unplayable (Observation 1 assumes N ≠ ∅); excludes no playable sequence
--   - encoding: (possibly randomized) allocation policy A, E[·] over its randomness → probability space (Ω, μ) with a deterministic non-anticipating policy A ω for each ω and ω ↦ A_ω(E) measurable for every E (IsRandPolicy); E[·] is the Bochner integral; reason: a mixed policy; behavioural randomization is equivalent; measurability makes E[A(E)] defined
--   - encoding: a policy maps the current node and the history of arrivals and decisions to a feasible allocation → PolicyFn n = History n → Request n → ℝⁿ with IsPolicy: the allocation is in Δ(N, q) for every playable request after every history; reason: non-anticipating by construction; requiring feasibility also after unreachable histories loses no policy (extend it arbitrarily feasibly)
--   - encoding: majorization x ⪯ y on ℝⁿ_{≥0} (Definition 2) → published RetailVariety.Fashion.Majorized x y on ℝⁿ (sorting permutations, equal totals, top-k sums); reason: Definition 2 verbatim on ℝⁿ; every compared vector here is a nonnegative load vector
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Theorem 4, p. 24

import Mathlib
import Definitions.hex_13.hex_2a.Def_WaterFillingMinimax_Adaptive

open Finset MeasureTheory RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Theorem 4** (Adaptive Majorization Minimality; Banerjee, Deo-Campo Vuong and Kleinberg,
*Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Theorem 4, p. 24).
Fix `n, m ∈ ℕ` and `q > 0`. Given any (possibly randomized) allocation policy `A` and any
oblivious request sequence `E ∈ E_{n,m,q}`, there is an adaptive request sequence `E'` (in
`E_{n,m,q}`) for which `WF(E) ⪯ A(E')` and `OPT(WF, E) ⪰ OPT(A, E')` with probability 1.

Formalization Note: the printed `WF(A(E'))` is a typo for `A(E')` (the proof on p. 26 and
Lemma 4 compare `WF(E)` with `A(E')`). `A(E')` and `OPT(A, E')` are the realized final load and
the `OPT` of the realized requests of `A ω` against `E'`; `OPT(WF, E) = OPT(E)` (Fact 3, `E`
oblivious). The relation holds for every `ω` (generalization of "with probability 1"). `E'` is in
the adaptive class `E_{n,m,q}` (playable requests summing to `q` against every feasible play). -/
theorem theorem_4 {n m : ℕ} {q : ℝ} (hq : 0 < q) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → PolicyFn n) (hA : IsRandPolicy μ A)
    (E : Fin m → Request n) (hE : E ∈ seqClass n m q) :
    ∃ adv : AdaptiveSeq n, InAdaptClass m q adv ∧
      ∀ ω : Ω, Majorized (WF E) (adaptLoad (A ω) adv m) ∧
        Majorized (OPT (adaptReq (A ω) adv m)) (OPT E) := by sorry

end WaterFillingMinimax
