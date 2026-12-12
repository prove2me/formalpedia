-- Prove2me | Theorems.hex_8e.hex_17.Thm_LogNegMonotone_logneg_not_concave
-- name    : LogNegMonotone.logneg_not_concave
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:54.168383+00:00
-- url     : https://prove2.me/theorems/8e174322-d172-567e-b6a2-c51de7a0f700
-- title:
--   Summary (p. 3) — the logarithmic negativity is not concave
-- statement:
--   The logarithmic negativity $LN(\sigma)=\log_2\|\sigma^\Gamma\|_1$ is not concave: there are two-qubit density matrices $\rho,\sigma$ with
--   $$LN\Big(\tfrac12\rho+\tfrac12\sigma\Big)<\tfrac12\big(LN(\rho)+LN(\sigma)\big).$$
--
--   Differences from the source:
--   - generalization: 'neither ... nor concave': some ensemble {p_i, ρ_i} has LN(Σ_i p_i ρ_i) < Σ_i p_i LN(ρ_i) → such an ensemble exists already among two two-qubit states with weights 1/2; reason: an existential claim; a two-qubit, equal-weight witness is in particular an ensemble violating concavity, so the Lean statement implies the source's (it mirrors the referenced non-convexity item)
--   - encoding: LN(ρ) = log ||ρ^Γ||_1 (Eq. (3)) → Real.logb 2 (P07.logNeg); reason: the proof on p. 3 writes log2; the sign of the gap does not depend on the base
-- source:
--   arXiv:quant-ph/0505071v2, Summary: the logarithmic negativity is not concave (p. 3)

import Mathlib
import Definitions.hex_14.hex_6d.Def_LogNegMonotone_Operations

open scoped Matrix ComplexOrder

noncomputable section

namespace LogNegMonotone

open QAlgorithms QAlgorithms.Papers.Independent.Independent1.P07

/-- arXiv:quant-ph/0505071v2, Summary (p. 3): the logarithmic negativity is not concave: there are
two two-qubit density matrices `ρ, σ` with `LN((ρ+σ)/2) < (LN(ρ) + LN(σ))/2`,
`LN = log₂ ‖·^Γ‖₁`. -/
theorem logneg_not_concave :
    ∃ rho sigma : Matrix (Bool × Bool) (Bool × Bool) ℂ,
      IsDensityMatrix rho ∧ IsDensityMatrix sigma ∧
        logNeg ((1/2 : ℂ) • rho + (1/2 : ℂ) • sigma) < (logNeg rho + logNeg sigma) / 2 := by sorry

end LogNegMonotone
