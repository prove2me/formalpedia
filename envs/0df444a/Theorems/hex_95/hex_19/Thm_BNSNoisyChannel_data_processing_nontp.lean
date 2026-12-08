-- Prove2me | Theorems.hex_95.hex_19.Thm_BNSNoisyChannel_data_processing_nontp
-- name    : BNSNoisyChannel.data_processing_nontp
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:43:59.051205+00:00
-- url     : https://prove2.me/theorems/951998e7-92b2-5c2e-b32a-480a7035975b
-- title:
--   Eq. (7.22) remark — $I(\rho,\mathcal E_1)\ge I(\rho,\mathcal E_2\circ\mathcal E_1)$ for trace-preserving $\mathcal E_2$ and any operation $\mathcal E_1$
-- statement:
--   Let $\mathcal E_1$ be a quantum operation (completely positive, trace-non-increasing, not necessarily trace-preserving), $\rho$ a density operator with $\operatorname{tr}\mathcal E_1(\rho)>0$, and $\mathcal E_2$ a trace-preserving operation on the output space of $\mathcal E_1$. Then
--   $$I(\rho,\mathcal E_1)\ge I(\rho,\mathcal E_2\circ\mathcal E_1).$$
--
--   Differences from the source:
--   - encoding: I(rho, E1) for a quantum operation E1 → hypothesis tr E1(rho) > 0; reason: (7.3) divides by tr E1(rho) (and tr (E2 o E1)(rho) = tr E1(rho)); the hypothesis excludes only the undefined case
--   - generalization: E1, E2 on a d-dimensional Q with Q′ also d-dimensional (convention, p. 3) → E1 from C^a to C^b and E2 from C^b to C^c, arbitrary finite spaces; reason: the paper states (p. 14) that all its results go through for different input and output spaces; equal spaces are the paper's case, so the statement specializes to it
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Eq. (7.22) remark: second data-processing inequality without trace preservation of E1 (Sec. VII A), p. 10

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. VII A, Eq. (7.22) and the remark after it, p. 10: the second data-processing inequality
`I(ρ, E₁) ≥ I(ρ, E₂ ∘ E₁)` holds for every quantum operation `E₁` (not necessarily
trace-preserving) and density `ρ` with `tr E₁(ρ) > 0`, provided `E₂` is trace-preserving. -/
theorem data_processing_nontp {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype c] [DecidableEq c] (E₁ : Op a b) (E₂ : Op b c)
    (h₁ : IsQuantumOperation E₁) (h₂ : IsChannel E₂) (ρ : Matrix a a ℂ) (hρ : IsDensity ρ)
    (hpos : 0 < (E₁ ρ).trace.re) :
    coherentInfo ρ (E₂ ∘ E₁) ≤ coherentInfo ρ E₁ := by sorry

end BNSNoisyChannel
