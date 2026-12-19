-- Prove2me | Theorems.hex_79.hex_a1.Thm_MultiQHT_proposition_6_1
-- name    : MultiQHT.proposition_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:33.942189+00:00
-- url     : https://prove2.me/theorems/79a1c329-1e32-5914-bb98-0e40445516d4
-- title:
--   Proposition 6.1 — variational expressions $\mathrm{Err}^{(I)}_\mu=\sup_{\gamma\ge0}\{\operatorname{Tr}[\rho\wedge\gamma\sigma]-\gamma\mu\}$ and the analogue for $\mathrm{Err}^{(II)}_\varepsilon$
-- statement:
--   For density operators $\rho,\sigma$ on a separable Hilbert space and all $\mu,\varepsilon\ge0$ (zero included):
--   - (108) $\mathrm{Err}^{(I)}_\mu(\rho\|\sigma)=\sup_{\gamma\ge0}\{\operatorname{Tr}[\rho\wedge\gamma\sigma]-\gamma\mu\}$;
--   - (109) $\mathrm{Err}^{(II)}_\varepsilon(\rho\|\sigma)=\sup_{\gamma\ge0}\{\operatorname{Tr}[\gamma\rho\wedge\sigma]-\gamma\varepsilon\}$.
--
--   Differences from the source:
--   - encoding: trace-class operators and Tr on a separable Hilbert space; Tr of a real quantity → published IsModulusTraceClass and basisOperatorTrace (scalar field ℂ); real quantities as the real part of the trace; reason: the basis trace is the trace on trace-class operators and is basis independent; every trace compared is real; same instances
--   - encoding: A ∧ B = (A + B − |A − B|)/2 (18) → opMin A B = (1/2)(A + B − CFC.abs (A − B)); reason: CFC.abs X is the positive square root of X†X, the operator modulus; same operator
--   - encoding: Err = sup_{γ≥0} {…} → IsLUB of the set of values over γ ≥ 0 at Err; reason: the supremum need not be attained; IsLUB is the supremum without a junk value
-- source:
--   arXiv:2606.06246v1, Proposition 6.1, p. 15

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_ee.hex_20.Def_HayashiHoeffding_IsDensityOp
import Definitions.hex_cf.hex_ef.Def_MultiQHT_Operators
import Definitions.hex_c9.hex_71.Def_MultiQHT_Testing

open QAlgorithms.Papers.Independent.Next46.P02

/-!
Proposition 6.1 of H.-C. Cheng and P.-C. Liu, arXiv:2606.06246v1, p. 15 (variational expression;
credited to [74, Proposition 3.2] and proved in the paper), for density operators on a separable,
possibly infinite-dimensional Hilbert space. "`= sup_{γ ≥ 0}`" is stated as "is the least upper
bound of the set of values over `γ ≥ 0`" (`IsLUB`); the supremum need not be attained.
-/

namespace MultiQHT

/-- Proposition 6.1: for all `μ, ε ≥ 0`, (108) `Err^{(I)}_μ(ρ‖σ) = sup_{γ≥0} {Tr[ρ ∧ γσ] − γμ}` and
(109) `Err^{(II)}_ε(ρ‖σ) = sup_{γ≥0} {Tr[γρ ∧ σ] − γε}`. -/
theorem proposition_6_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (ρ σ : H →L[ℂ] H) (hρ : HayashiHoeffding.IsDensityOp ρ) (hσ : HayashiHoeffding.IsDensityOp σ)
    (μ ε : ℝ) (hμ : 0 ≤ μ) (hε : 0 ≤ ε) :
    IsLUB {x : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧
        x = (basisOperatorTrace (opMin ρ ((γ : ℂ) • σ))).re - γ * μ} (errI μ ρ σ) ∧
      IsLUB {x : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧
        x = (basisOperatorTrace (opMin ((γ : ℂ) • ρ) σ)).re - γ * ε} (errII ε ρ σ) := by sorry

end MultiQHT
