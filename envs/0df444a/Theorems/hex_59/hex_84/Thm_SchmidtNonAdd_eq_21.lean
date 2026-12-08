-- Prove2me | Theorems.hex_59.hex_84.Thm_SchmidtNonAdd_eq_21
-- name    : SchmidtNonAdd.eq_21
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:09.730972+00:00
-- url     : https://prove2.me/theorems/59840778-3d3d-573e-b8ee-1234c5caa5f5
-- title:
--   Eq. (21) — $C^{(0,\infty)}_{c,IO}(\omega_\alpha)=\log_2(\alpha+1)$ at $\alpha=2^{1/n}-1$
-- statement:
--   Let $n\ge1$ be an integer and $\alpha=2^{1/n}-1$. Then $\frac1k\log_2 r_c(\omega_\alpha^{\otimes k})\to\log_2(\alpha+1)\ (=1/n)$ as $k\to\infty$; that is, $C^{(0,\infty)}_{c,IO}(\omega_\alpha)=\log_2(\alpha+1)$.
--
--   Differences from the source:
--   - reading: 'whenever α = 2^{1/n} − 1 for some integer n' → for every integer n ≥ 1, at α = 2^{1/n} − 1; reason: 'whenever' quantifies over all such α; n ≥ 1 for 2^{1/n} to be defined; n = 1 (α = 1, ω_1 = φ_2 pure) is included as printed, although it lies outside Theorem 2's range
--   - reading: C^(0,∞)_{c,IO}(ω_α), defined operationally in Eq. (8) (printed garbled) → regCoherenceCost ρ = lim_n (1/n) log₂ r_c(ρ^{⊗n}) (limUnder), with convergence of the sequence asserted; reason: the expression the proof bounds (Eq. (20)); Eq. (9), quoted from [23], identifies the zero-error IO cost with log₂ r_c; the paper's 'lim' presupposes existence
--   - encoding: minimum over pure-state ensembles {p_i, |ψ_i⟩} of max_i r(ψ_i) (Eqs. (2), (9)) → least k with ρ = Σ_a |v_a⟩⟨v_a| for a finite family of unnormalized vectors v_a, each of rank ≤ k (sInf over ℕ); reason: v_a = √p_a ψ_a; finite ensembles suffice (Carathéodory); the set is nonempty for every state, so the value is the same
-- source:
--   Q. Yue and E. Chitambar, The Zero-error Entanglement Cost is Highly Non-Additive, arXiv:1808.10516v1, Eq. (21) (p. 4), p. 4 (PDF p. 4)

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

namespace SchmidtNonAdd

/-- arXiv:1808.10516v1, Eq. (21) (p. 4): for every integer `n ≥ 1` and `α = 2^{1/n} − 1`,
`(1/k) log₂ r_c(ω_α^{⊗k}) → log₂(α + 1)`, i.e. `C^(0,∞)_{c,IO}(ω_α) = log₂(α + 1)`. -/
theorem eq_21 (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (hα : α = (2 : ℝ) ^ ((1 : ℝ) / n) - 1) :
    Tendsto (cohCostSeq (omega α)) atTop (𝓝 (Real.logb 2 (α + 1))) := by sorry

end SchmidtNonAdd
