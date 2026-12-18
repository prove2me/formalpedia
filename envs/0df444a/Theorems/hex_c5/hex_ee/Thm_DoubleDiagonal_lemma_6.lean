-- Prove2me | Theorems.hex_c5.hex_ee.Thm_DoubleDiagonal_lemma_6
-- name    : DoubleDiagonal.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:05.493093+00:00
-- url     : https://prove2.me/theorems/c5ee00b9-cd59-5675-a142-4b58b5b96c02
-- title:
--   Lemma 6 — boundary behaviour of Ψ
-- statement:
--   Under Assumption 2, for every $\alpha_L\in(0,1)$: (i) $\Psi(a,\alpha_L)\to(\alpha_L-1)/(\alpha_L-2)$ as $a\to0^+$, and this limit is positive; (ii) $\Psi(a,\alpha_L)\to0$ from below as $a\to+\infty$. In particular $\Psi(\cdot,\alpha_L)>0$ on some interval $(0,\eta)$ and $\Psi(a,\alpha_L)<0$ for all sufficiently large $a$.
--
--   Differences from the source:
--   - encoding: Ψ = ℬ_DD + ℬ_TSRN with ℬ derivatives (Definition 3, §7.4) → Ψ built from derivWithin within ε ≥ 0; reason: derivWithin is the derivative whenever it exists; its existence is asserted in Theorems 2 and 3
--   - encoding: the steady state (asserted unique in §3.3, used in §A.5) → a chosen solution (Classical.epsilon) of the steady-state equations in the physical range; reason: Lean needs one value; it is the paper's steady state whenever that is unique, as the paper asserts
-- source:
--   arXiv:2610.41294v1, Lemma 6, p. 13 (PDF 13)

import Mathlib
import Definitions.hex_26.hex_d1.Def_DoubleDiagonal_CombinedBias

namespace DoubleDiagonal

open Filter Topology

/-- Lemma 6 (arXiv:2610.41294v1, p. 13).  Under Assumption 2, for fixed `α_L ∈ (0, 1)`:
(i) `Ψ(a, α_L) → (α_L − 1)/(α_L − 2) > 0` as `a → 0⁺`; (ii) `Ψ(a, α_L) → 0⁻` as `a → +∞`.
In particular `Ψ` is strictly positive near `a = 0` and strictly negative for all sufficiently
large `a`. -/
theorem lemma_6 (αL : ℝ) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun a => combinedBias a αL) (𝓝[>] 0) (𝓝 ((αL - 1) / (αL - 2))) ∧
    0 < (αL - 1) / (αL - 2) ∧
    Tendsto (fun a => combinedBias a αL) atTop (𝓝[<] 0) ∧
    (∃ η > 0, ∀ a ∈ Set.Ioo 0 η, 0 < combinedBias a αL) ∧
    (∃ A : ℝ, ∀ a ≥ A, combinedBias a αL < 0) := by sorry

end DoubleDiagonal
