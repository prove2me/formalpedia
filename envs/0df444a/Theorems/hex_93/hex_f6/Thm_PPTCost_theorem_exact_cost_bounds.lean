-- Prove2me | Theorems.hex_93.hex_f6.Thm_PPTCost_theorem_exact_cost_bounds
-- name    : PPTCost.theorem_exact_cost_bounds
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:45:43.283747+00:00
-- url     : https://prove2.me/theorems/93f60e24-c993-51c1-854e-dd1bd1ade36f
-- title:
--   Theorem — $\log_2\operatorname{tr}|\rho^\Gamma|\le E_{ppt}(\rho)\le\log_2 Z(\rho)$ for the exact PPT-entanglement cost
-- statement:
--   Let $\rho$ be a state on $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$. For each $n$ let $K_n$ be the least integer $K\ge1$ such that some PPT-operation (a completely positive trace-preserving $\Psi$ with $\Gamma\circ\Psi\circ\Gamma$ completely positive) maps the maximally entangled state $\Phi(K)$ exactly onto $\rho^{\otimes n}$, and let $r_n=\frac1n\log_2K_n$; the PPT-entanglement cost for exact preparation is $E_{ppt}(\rho)=\lim_nr_n$. Then
--   $$\log_2\operatorname{tr}|\rho^\Gamma|\ \le\ \liminf_{n\to\infty}r_n\qquad\text{and}\qquad\limsup_{n\to\infty}r_n\ \le\ \log_2Z(\rho),$$
--   where
--   $$Z(\rho)=\operatorname{tr}|\rho^\Gamma|+d_Ad_B\,\max\bigl(0,-\lambda_{\min}(|\rho^\Gamma|^\Gamma)\bigr).$$
--   In particular $\log_2\operatorname{tr}|\rho^\Gamma|\le E_{ppt}(\rho)\le\log_2Z(\rho)$ whenever the limit exists.
--
--   Differences from the source:
--   - generalization: E_ppt(ρ) = lim_n r_n, bounds log₂ tr|ρ^Γ| ≤ E_ppt(ρ) ≤ log₂ Z(ρ) → log₂ tr|ρ^Γ| ≤ liminf_n r_n and limsup_n r_n ≤ log₂ Z(ρ); reason: the paper does not show that the limit exists; the Lean bounds hold without it and give the paper's bounds whenever the limit exists
--   - reading: PPT-operations: maps sending PPT states to PPT states (p. 1); CPTP with Γ∘Ψ∘Γ positive (proof, p. 2) → CPTP maps Ψ with Γ∘Ψ∘Γ completely positive (published IsCPPTChannel); reason: the paper follows Rains [12], whose PPT-operations are this class; it is the class of the proof's map
--   - reading: exact preparation inf_Ψ tr|ρ^{⊗n} − Ψ(Φ(2^{r_n n}))| = 0 → some PPT-operation Ψ with Ψ(Φ(K)) = ρ^{⊗n}, K ≥ 1 an integer and r_n = log₂K / n; reason: the PPT-operations from C^K ⊗ C^K form a compact set, so the infimum is attained; Φ(K) needs an integer K
--   - reading: dim(ρ) in Z(ρ) → d_A · d_B (card A · card B); reason: dim(ρ) is the dimension of the space ρ acts on; the proof's correction term α𝟙 has trace α·dim(ρ)
--   - encoding: λ_min(|ρ^Γ|^Γ) → infimum of the Rayleigh quotient over unit vectors (published leastEigenvalue); reason: |ρ^Γ|^Γ is Hermitian, so this is its least eigenvalue
--   - encoding: real-valued costs and logarithms → EReal (log₂ via ENNReal.log), rates indexed from blocklength n+1; reason: Lean convention; the values agree and limits are unaffected by the index shift
--   - encoding: a state on C^{d_A} ⊗ C^{d_B} → finite index types A, B with [Nonempty A] [Nonempty B]; reason: a trace-one matrix needs nonempty factors, so no state is excluded; λ_min needs a nonempty index set
-- source:
--   K. Audenaert, M. B. Plenio, J. Eisert, The entanglement cost under operations preserving the positivity of partial transpose, arXiv:quant-ph/0207146v1, Theorem (unnumbered, p. 2), p. 2 (PDF p. 2)

import Mathlib
import Definitions.hex_61.hex_88.Def_QAlgorithms_Papers_Independent_Extend50_P16
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_57.hex_05.Def_PPTCost_Rates

open QAlgorithms
open QAlgorithms.Papers.Independent.Extend50.P16 (BipMat exactCost bipartiteLogNegativity logTwoReal priorUpperBound)

namespace PPTCost

/-- **Theorem (arXiv:quant-ph/0207146v1, p. 2).** For every state `ρ` on `ℂ^{d_A} ⊗ ℂ^{d_B}`,
`log₂ tr|ρ^Γ| ≤ E_ppt(ρ) ≤ log₂ Z(ρ)` with
`Z(ρ) = tr|ρ^Γ| + d_A d_B · max(0, −λ_min(|ρ^Γ|^Γ))`. The exact-preparation rates
`r_n = (1/n) log₂ K_n` need not converge, so the lower bound is stated for their `liminf` and the
upper bound for their `limsup` (the published `exactCost`); together they give the paper's
bounds for `E_ppt = lim_n r_n`. -/
theorem theorem_exact_cost_bounds {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (rho : BipMat A B) (hrho : IsDensityMatrix rho) :
    bipartiteLogNegativity rho ≤ exactCostLiminf rho ∧
      exactCost rho ≤ logTwoReal (priorUpperBound rho) := by sorry

end PPTCost
