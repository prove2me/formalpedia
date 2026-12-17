-- Prove2me | Theorems.hex_97.hex_30.Thm_WaterFillingMinimax_corollary_1
-- name    : WaterFillingMinimax.corollary_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:21:45.334243+00:00
-- url     : https://prove2.me/theorems/97302a88-ee31-51e4-a3be-798d13d492f9
-- title:
--   Corollary 1 — water-filling minimizes worst-case $\alpha$-regret among deterministic policies for every Schur-monotone objective
-- statement:
--   Fix $n,m$, $q>0$, $\alpha>0$, and a deterministic allocation policy $\mathcal A$. Then:
--   1. for every Schur-concave $f:\mathbb R^n_{\ge0}\to\mathbb R_{\ge0}$, $\mathrm{Reg}^{\max}_{(n,m,q),\alpha,f}(\mathrm{WF})\le\mathrm{Reg}^{\max}_{(n,m,q),\alpha,f}(\mathcal A)$;
--   2. for every Schur-convex $g:\mathbb R^n_{\ge0}\to\mathbb R_{\ge0}$, $\mathrm{Reg}^{\min}_{(n,m,q),\alpha,g}(\mathrm{WF})\le\mathrm{Reg}^{\min}_{(n,m,q),\alpha,g}(\mathcal A)$.
--
--   Differences from the source:
--   - encoding: the two claims joined by 'or' (Schur-concave f maximized, or Schur-convex g minimized) → the conjunction of the two claims; reason: the paper states both claims
--   - encoding: max_{ℓ∈Δ(E)} f(ℓ), min_{ℓ∈Δ(E)} g(ℓ), sup over E of the costs → ⨆ / ⨅ in EReal (optMax, optMin, regMax, regMin); reason: the maximum is attained at OPT(E) for Schur-monotone objectives (Fact 2); EReal avoids junk values of real sSup
--   - encoding: Reg of a deterministic policy (WF) → detRegMax/detRegMin: the randomized regret on the one-point space Unit with the Dirac measure; reason: a deterministic policy is the randomized policy with a trivial seed space
--   - encoding: objective f : ℝⁿ_{≥0} → ℝ_{≥0} → f : (Fin n → ℝ) → ℝ with NonnegObjective f and Schur/symmetry/concavity conditions on the orthant only; reason: values off the orthant are never used; same objectives
--   - encoding: a policy maps the current node and the history of arrivals and decisions to a feasible allocation → PolicyFn n = History n → Request n → ℝⁿ with IsPolicy: the allocation is in Δ(N, q) for every playable request after every history; reason: non-anticipating by construction; requiring feasibility also after unreachable histories loses no policy (extend it arbitrarily feasibly)
--   - encoding: offline nodes [n], online nodes t ∈ [m] (1-based) → Fin n, Fin m (0-based); reason: Lean indexing convention; same instances
--   - encoding: E ∈ E_{n,m,q}: N_t ⊆ [n], q_t > 0, Σ_t q_t = q → InSeqClass: additionally N_t ≠ ∅; reason: Δ(N_t, q_t) = ∅ when N_t = ∅ and q_t > 0, so such a node is unplayable (Observation 1 assumes N ≠ ∅); excludes no playable sequence
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Corollary 1, p. 9

import Mathlib
import Definitions.hex_e1.hex_9f.Def_WaterFillingMinimax_Regret

open Finset MeasureTheory RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Corollary 1** (Deterministic Minimax Optimality of WF; Banerjee, Deo-Campo Vuong and
Kleinberg, *Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Corollary 1, p. 9).
Fix `n, m`, `q > 0`, `α > 0`. For every Schur-concave objective `f : ℝⁿ_{≥0} → ℝ_{≥0}` and every
deterministic allocation policy `A`, `Reg^max_{(n,m,q),α,f}(WF) ≤ Reg^max_{(n,m,q),α,f}(A)`; for
every Schur-convex `g : ℝⁿ_{≥0} → ℝ_{≥0}`, `Reg^min_{(n,m,q),α,g}(WF) ≤ Reg^min_{(n,m,q),α,g}(A)`.

Formalization Note: regrets are suprema in `EReal` over `E_{n,m,q}` of
`α · sup_{Δ(E)} f - f(A(E))` (resp. `g(A(E)) - α · inf_{Δ(E)} g`); a deterministic policy is any
feasible non-anticipating rule (`IsPolicy`). Objectives are functions on `ℝⁿ` constrained only on
the orthant. The paper's "or" is the conjunction of the two claims. -/
theorem corollary_1 {n m : ℕ} {q α : ℝ} (hq : 0 < q) (hα : 0 < α) (A : PolicyFn n)
    (hA : IsPolicy A) :
    (∀ f : (Fin n → ℝ) → ℝ, SchurConcaveOn f → NonnegObjective f →
      detRegMax n m q α f wfPolicy ≤ detRegMax n m q α f A) ∧
    (∀ g : (Fin n → ℝ) → ℝ, SchurConvexOn g → NonnegObjective g →
      detRegMin n m q α g wfPolicy ≤ detRegMin n m q α g A) := by sorry

end WaterFillingMinimax
