-- Prove2me | Theorems.hex_72.hex_19.Thm_RegChannelRenyi_lemma_3_7
-- name    : RegChannelRenyi.lemma_3_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:41.354422+00:00
-- url     : https://prove2.me/theorems/721973d0-c201-52cc-9676-76bd7933533e
-- title:
--   Lemma 3.7: D_α(ρ‖σ) ≤ D_{α,M}(ρ‖σ) + log v for σ with v distinct positive eigenvalues
-- statement:
--   Let $\rho\in S(H)$, $\sigma\ge0$ and $\alpha\ge1$. If $\sigma$ has $v$ distinct positive eigenvalues, then $D_\alpha(\rho\|\sigma)\le D_{\alpha,M}(\rho\|\sigma)+\log v$ (51), where $D_1=D$ and $D_{1,M}=D_M$.
--
--   Differences from the source:
--   - encoding: values in [−∞, +∞] → EReal (+∞ = ⊤); reason: Lean convention; same values
--   - encoding: v = number of distinct positive eigenvalues of σ → ncard {x ∈ spectrum ℝ σ | 0 < x}, log 0 := 0; reason: at σ = 0 (v = 0) both sides are +∞ (ρ ≪̸ 0), so the convention changes no instance
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Lemma 3.7, p. 7

import Mathlib
import Definitions.hex_67.hex_bd.Def_RegChannelRenyi_Divergence

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Lemma 3.7 (arXiv:2609.29885v1, p. 7): for `ρ ∈ S(H)`, `σ ≥ 0` and `α ≥ 1`, if `σ` has `v`
distinct positive eigenvalues then `D_α(ρ‖σ) ≤ D_{α,M}(ρ‖σ) + log v` (51) (`D_1 = D`). -/
theorem lemma_3_7 {d : Type} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsDensity ρ) (hσ : σ.PosSemidef) (α : ℝ) (hα : 1 ≤ α) :
    renyiDiv α ρ σ ≤
      measured α ρ σ + ((Real.log ({x ∈ spectrum ℝ σ | 0 < x}.ncard : ℝ) : ℝ) : EReal) := by sorry

end RegChannelRenyi
