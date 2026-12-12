-- Prove2me | Theorems.hex_82.hex_26.Thm_PerfCompQPS_eq_4_2
-- name    : PerfCompQPS.eq_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:30:17.984619+00:00
-- url     : https://prove2.me/theorems/8226948d-bfc4-5bb1-919e-c5cb7caecda3
-- title:
--   Equation (4.2): F(N_qq(ρ), σ_qq) = ½F(Tr_{∖W}ρ, I_W/dim W) + ½F(R(ρ), I_Z/2)
-- statement:
--   Let $\mathsf M'$ be any finite register, $\mathsf W$ a register of $w$ qubits, $E$ an operator on $(\mathsf M',\mathsf W)$ with $0\preceq E\preceq I$, and $\rho$ a state on $\mathsf X=(\mathsf A,\mathsf M',\mathsf W)$. Then, with $F$ the root fidelity,
--   $$F(N_{qq}(\rho),\sigma_{qq})=\tfrac12F\big(\operatorname{Tr}_{\setminus\mathsf W}(\rho),I_{\mathsf W}/2^w\big)+\tfrac12F\big(R(\rho),I_{\mathsf Z}/2\big).$$
--
--   Differences from the source:
--   - generalization: E the acceptance effect of the qq-QAM verifier's final action on (M′, W) → E any operator with 0 ⪯ E ⪯ I on (M′, W), M′ any finite register; reason: the identity uses only 0 ⪯ E ⪯ I; the verifier's effect is such an operator
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Equation (4.2) (Section 4.1, PDF 17), p. 17

import Definitions.hex_71.hex_6a.Def_PerfCompQPS_FixedCI
import Definitions.hex_df.hex_92.Def_PerfCompQPS_Constants

open Matrix

namespace PerfCompQPS

open NovyPQZK.Main (fidelity IsDensity)
open scoped ComplexOrder

/-- Equation (4.2) (p. 17): for every effect `0 ⪯ E ⪯ I` on `(M', W)` and every state `ρ` on
`X = (A, M', W)`, `F(N_qq(ρ), σ_qq) = ½ F(Tr_{∖W}(ρ), I_W/dim(W)) + ½ F(R(ρ), I_Z/2)`, `F` the root
fidelity. -/
theorem eq_4_2 {μ : Type} [Fintype μ] [DecidableEq μ] (w : ℕ)
    (E : Matrix (μ × (Fin w → Bool)) (μ × (Fin w → Bool)) ℂ)
    (hE0 : E.PosSemidef) (hE1 : (1 - E).PosSemidef)
    (ρ : Matrix ((Bool × μ) × (Fin w → Bool)) ((Bool × μ) × (Fin w → Bool)) ℂ)
    (hρ : IsDensity ρ) :
    fidelity (nqq E ρ) (sigmaQQ w) =
      1 / 2 * fidelity (WildeQIT.partialTraceLeft ρ) (((2 : ℂ) ^ w)⁻¹ • (1 : Matrix _ _ ℂ)) +
      1 / 2 * fidelity (calibR E ρ) ((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) := by sorry

end PerfCompQPS
