-- Prove2me | Theorems.hex_b2.hex_4a.Thm_WaterFillingMinimax_corollary_3
-- name    : WaterFillingMinimax.corollary_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:30:07.572413+00:00
-- url     : https://prove2.me/theorems/b24ab416-75ef-598e-9fd6-bdf4cc321dfb
-- title:
--   Corollary 3 — $\mathrm{Reg}^{\max}_{(n,:,:),\alpha,f}(\mathrm{WF})=\sup_{0\le\ell(1)\le\cdots\le\ell(n),\,\ell\neq0}(\alpha f(\ell)-f(H\ell))$ (corrected: $\ell\neq0$)
-- statement:
--   Let $n\in\mathbb N$, $\alpha>0$, and let $f:\mathbb R^n_{\ge0}\to\mathbb R_{\ge0}$ be Schur-concave. Let $H(i,j)=\mathbf 1\{i\ge j\}/(n-j+1)$. Then, in the extended reals,
--   $$\mathrm{Reg}^{\max}_{(n,:,:),\alpha,f}(\mathrm{WF})=\sup_{\ell\in\mathbb R^n:\,0\le\ell(1)\le\cdots\le\ell(n),\ \ell\neq0}\big(\alpha\cdot f(\ell)-f(H\ell)\big).$$
--
--   Differences from the source:
--   - correction: sup over ℓ ∈ ℝⁿ with 0 ≤ ℓ(1) ≤ ⋯ ≤ ℓ(n) → the same sup restricted to ℓ ≠ 0; reason: false as printed: ℓ = 0 contributes (α − 1) f(0) but every request sequence has q > 0; for n = 1, f(x) = 1{x = 0} (Schur-concave) and α = 2 the left side is 0 and the printed right side is ≥ 1; the proof only uses ℓ = OPT(Ẽ)↑ ≠ 0 and Observation 6's sequences (DISPROOF.md)
--   - encoding: Reg^max_{(n,:,:)} and the sup as real numbers → EReal (both sides may be +∞); reason: the (n,:,:) supremum can be infinite
--   - encoding: Reg of a deterministic policy (WF) → detRegMax/detRegMin: the randomized regret on the one-point space Unit with the Dirac measure; reason: a deterministic policy is the randomized policy with a trivial seed space
--   - encoding: objective f : ℝⁿ_{≥0} → ℝ_{≥0} → f : (Fin n → ℝ) → ℝ with NonnegObjective f and Schur/symmetry/concavity conditions on the orthant only; reason: values off the orthant are never used; same objectives
--   - encoding: H (1-based) → harmonicMatrix n (0-based); reason: index shift; same matrix
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Corollary 3, p. 11

import Mathlib
import Definitions.hex_1a.hex_6d.Def_WaterFillingMinimax_Algorithms

open Finset RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Corollary 3** (Minimax Regret Characterization; Banerjee, Deo-Campo Vuong and Kleinberg,
*Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Corollary 3, p. 11), with
the boundary repair `ℓ ≠ 0` (corrected). For any `n`, any `α > 0` and any Schur-concave
`f : ℝⁿ_{≥0} → ℝ_{≥0}`, with `H(i, j) = 1{i ≥ j}/(n - j + 1)`,
`Reg^max_{(n,:,:),α,f}(WF) = sup_{ℓ ∈ ℝⁿ, 0 ≤ ℓ(1) ≤ ⋯ ≤ ℓ(n), ℓ ≠ 0} (α · f(ℓ) - f(Hℓ))`.

Formalization Note (correction): the printed supremum also ranges over `ℓ = 0`, contributing
`(α - 1) f(0)`, which no request sequence realizes (`q > 0`). Counterexample to the printed
version: `n = 1`, `f(x) = 1{x = 0}` (Schur-concave: only `0` has total `0`), `α = 2`: every
`E` has `OPT(E) = WF(E) = (q)` with `q > 0`, so the left side is `0`, while the printed right side
is at least `(2 - 1) · 1 = 1`. Zero entries elsewhere stay allowed (`OPT(Ẽ)↑` may contain zeros).
Both sides are in `EReal` (they may be `+∞`); `Reg_{(n,:,:)}` is the supremum over `m ∈ ℕ`,
`q > 0` and `E ∈ E_{n,m,q}`. -/
theorem corollary_3 (n : ℕ) (α : ℝ) (hα : 0 < α) (f : (Fin n → ℝ) → ℝ)
    (hf : SchurConcaveOn f) (hf0 : NonnegObjective f) :
    detRegMaxAll n α f wfPolicy =
      ⨆ ℓ ∈ {ℓ : Fin n → ℝ | Nonneg ℓ ∧ Monotone ℓ ∧ ℓ ≠ 0},
        ((α * f ℓ - f ((harmonicMatrix n).mulVec ℓ) : ℝ) : EReal) := by sorry

end WaterFillingMinimax
