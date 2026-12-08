-- Prove2me | Theorems.hex_c4.hex_14.Thm_StabExtentRank_corollary_6_4
-- name    : StabExtentRank.corollary_6_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:10.217626+00:00
-- url     : https://prove2.me/theorems/c4140492-e9b1-5481-bd40-39cd89e548bd
-- title:
--   Corollary 6.4 — magic-state tensor powers
-- statement:
--   Let $|\phi\rangle\in\mathbb C^2$ be a fixed normalized non-stabilizer state. For every fixed $0\le\delta<1$,
--   $$\chi_\delta(|\phi\rangle^{\otimes n})=\Omega_{\phi,\delta}\Big(\frac{n^2}{\log n}\Big),$$
--   that is, there are $c>0$ and $N$, depending on $\phi$ and $\delta$, with $\chi_\delta(|\phi\rangle^{\otimes n})\ge cn^2/\log_2n$ for all $n\ge N$. In particular, for $|T\rangle=(|0\rangle+e^{i\pi/4}|1\rangle)/\sqrt2$,
--   $$\chi_\delta(|T\rangle^{\otimes n})=\Omega_\delta\Big(\frac{n^2}{\log n}\Big).\tag{6.4}$$
--
--   Differences from the source:
--   - reading: Ω_{ϕ,δ}(n²/log n) → ∃ c > 0 ∃ N ∀ n ≥ N, c n²/log₂ n ≤ χ_δ(ϕ^{⊗n}), with c, N chosen after ϕ and δ; reason: the subscript names what the constants depend on
--   - encoding: non-stabilizer state → ¬ IsStabilizerState ϕ; reason: IsStabilizerState contains every global phase of the six one-qubit stabilizer states
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Corollary 6.4, p. 21

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Corollary 6.4 (Magic-state tensor powers; arXiv:2610.06819v1, p. 21). For every fixed
normalized non-stabilizer state `ϕ ∈ ℂ²` and every fixed `0 ≤ δ < 1`,
`χ_δ(ϕ^{⊗n}) = Ω_{ϕ,δ}(n² / log n)`; in particular, for `|T⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2`,
`χ_δ(|T⟩^{⊗n}) = Ω_δ(n² / log n)` (eq. (6.4)). -/
theorem corollary_6_4 :
    (∀ ϕ : QState 1, normSq ϕ = 1 → ¬ IsStabilizerState ϕ → ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        c * (n : ℝ) ^ 2 / Real.logb 2 n ≤ (approxRank δ (tensorPow ϕ n) : ℝ)) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        c * (n : ℝ) ^ 2 / Real.logb 2 n ≤ (approxRank δ (tensorPow tState n) : ℝ)) := by sorry

end StabExtentRank
