-- Prove2me | Theorems.hex_5a.hex_cd.Thm_WaterFillingMinimax_lemma_4
-- name    : WaterFillingMinimax.lemma_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:37:59.703911+00:00
-- url     : https://prove2.me/theorems/5acd1b74-cfe7-5236-a2b2-8e2044037f98
-- title:
--   Lemma 4 — adaptive policy deviation via Algorithm 4 (corrected: $S_1=\tilde N_1$)
-- statement:
--   Let $\mathcal A$ be a (possibly randomized) policy and $\tilde E\in\mathcal E^{\mathrm{nest}}_{n,m,q}$ an oblivious nested sequence. Run Algorithm 4 from $S_1=\{i:\tilde\mu_i\ge1\}$, with any valid tie-breaking. Its output is an adaptive request sequence $E'\in\mathcal E_{n,m,q}$ such that, for every realization $\omega$ of $\mathcal A$'s randomness, $\mathrm{WF}(\tilde E)\preceq\mathcal A(E')$ and $\mathrm{OPT}(\mathrm{WF},\tilde E)\sim\mathrm{OPT}(\mathcal A,E')$.
--
--   Differences from the source:
--   - correction: Algorithm 4 initializes S_1 = [n] → S_1 = Ñ_1 = {i | μ̃_i ≥ 1}; reason: false as printed when an offline node has no neighbour: n = 2, m = 1, q = 1, Ẽ = (({1},1)), A = WF gives A(E') = (1/2,1/2), which does not majorize WF(Ẽ) = (1,0); identical to the printed algorithm when every offline node has a neighbour (DISPROOF.md)
--   - generalization: with probability 1 → for every ω; reason: the paper's proof (p. 25) is pathwise; implies the almost-sure statement
--   - generalization: remove the φ_t nodes with smallest load (ties unspecified) → every tie-breaking rule sel with ValidRemoval sel; reason: covers every tie-breaking
--   - reading: Algorithm 4: ℓ^A_t ← Σ_{s≤t} x^A_t → the realized load Σ_{s ≤ t} x^A_s; reason: typo: the sum index is s
--   - encoding: OPT(WF, Ẽ) for the oblivious Ẽ → OPT Ẽ; reason: WF is deterministic and Ẽ oblivious, so the realized requests are Ẽ (Fact 3)
--   - reading: adaptive sequences in E_{n,m,q}: the final trajectory has n, m, q → InAdaptClass: playable requests summing to q against every feasible play; reason: the paper does not say against which play; Algorithm 4's output satisfies the stronger policy-independent version
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
--   - encoding: E ∈ E_{n,m,q}: N_t ⊆ [n], q_t > 0, Σ_t q_t = q → InSeqClass: additionally N_t ≠ ∅; reason: Δ(N_t, q_t) = ∅ when N_t = ∅ and q_t > 0, so such a node is unplayable (Observation 1 assumes N ≠ ∅); excludes no playable sequence
--   - encoding: (possibly randomized) allocation policy A, E[·] over its randomness → probability space (Ω, μ) with a deterministic non-anticipating policy A ω for each ω and ω ↦ A_ω(E) measurable for every E (IsRandPolicy); E[·] is the Bochner integral; reason: a mixed policy; behavioural randomization is equivalent; measurability makes E[A(E)] defined
--   - encoding: a policy maps the current node and the history of arrivals and decisions to a feasible allocation → PolicyFn n = History n → Request n → ℝⁿ with IsPolicy: the allocation is in Δ(N, q) for every playable request after every history; reason: non-anticipating by construction; requiring feasibility also after unreachable histories loses no policy (extend it arbitrarily feasibly)
--   - encoding: majorization x ⪯ y on ℝⁿ_{≥0} (Definition 2) → published RetailVariety.Fashion.Majorized x y on ℝⁿ (sorting permutations, equal totals, top-k sums); reason: Definition 2 verbatim on ℝⁿ; every compared vector here is a nonnegative load vector
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Lemma 4, p. 24

import Mathlib
import Definitions.hex_13.hex_2a.Def_WaterFillingMinimax_Adaptive

open Finset MeasureTheory RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Lemma 4** (Policy Deviation, adaptive; Banerjee, Deo-Campo Vuong and Kleinberg,
*Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Lemma 4, p. 24;
Algorithm 4, p. 25), with the boundary repair `S_1 = Ñ_1` (corrected). Given any policy `A` and an
oblivious nested sequence `Ẽ ∈ E^nest_{n,m,q}`, Algorithm 4 outputs an adaptive request sequence
`E' ∈ E_{n,m,q}` that guarantees `WF(Ẽ) ⪯ A(E')` and `OPT(WF, Ẽ) ∼ OPT(A, E')` with probability 1.

Formalization Note (correction): Algorithm 4 starts from `S_1 = Ñ_1 = {i | μ̃_i ≥ 1}` instead of
the printed `S_1 = [n]`; with the printed start the lemma fails for `n = 2, m = 1, q = 1,
Ẽ = (({1}, 1))` and `A = WF` (`A(E') = (1/2, 1/2)` does not majorize `WF(Ẽ) = (1, 0)`). The two
coincide whenever every offline node has a neighbour. The tie-breaking of "remove the `φ_t` nodes
with the smallest load" is any `ValidRemoval` rule `sel`. `OPT(WF, Ẽ) = OPT(Ẽ)` (`Ẽ` is oblivious);
`OPT(A, E')` and `A(E')` are those of the realized trajectory of `A ω`. The conclusion holds for
every `ω` (generalization of "with probability 1"; the paper's proof is pathwise). The typo
`ℓ^A_t = Σ_{s ≤ t} x^A_t` of Algorithm 4 is read as `Σ_{s ≤ t} x^A_s`. -/
theorem lemma_4 {n m : ℕ} {q : ℝ} (Et : Fin m → Request n) (hEt : Et ∈ nestClass n m q)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → PolicyFn n) (hA : IsRandPolicy μ A)
    (sel : Finset (Fin n) → ℕ → (Fin n → ℝ) → Finset (Fin n)) (hsel : ValidRemoval sel) :
    InAdaptClass m q (alg4 Et sel) ∧
    ∀ ω : Ω, Majorized (WF Et) (adaptLoad (A ω) (alg4 Et sel) m) ∧
      MajEquiv (OPT Et) (OPT (adaptReq (A ω) (alg4 Et sel) m)) := by sorry

end WaterFillingMinimax
