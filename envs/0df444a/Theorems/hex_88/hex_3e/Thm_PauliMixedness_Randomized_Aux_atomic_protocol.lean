-- Prove2me | Theorems.hex_88.hex_3e.Thm_PauliMixedness_Randomized_Aux_atomic_protocol
-- name    : PauliMixedness.Randomized.Aux.atomic_protocol
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:54:12.95968+00:00
-- url     : https://prove2.me/theorems/883ef078-49d9-5d27-9a90-b5f7381e4527
-- title:
--   Atomic test of Algorithm 1: random basis + KrawtCheck
-- statement:
--   Fix $N,k,\Delta,\beta,\delta$. There is a nonadaptive Pauli protocol $U$ using exactly the number of samples of amplified Algorithm 2 that draws a uniformly random setting $P\in\{X,Y,Z\}^N$, measures all copies in $P$, runs amplified KrawtCheck on the outcomes, and accepts when KrawtCheck answers NO. For every state $\rho$ whose outcome distributions are $r_{\rho,P}$,
--
--   $$\Pr_\rho[U\text{ accepts}]=1-3^{-N}\sum_{P}\Pr[\text{KrawtCheck}(r_{\rho,P})=\text{YES}].$$
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Near-Optimal Mixedness Testing with Pauli Measurements, STOC 2027 submission #231, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/231.pdf, Algorithm 1 lines 3-10, p.15

import Definitions.hex_b5.hex_e9.Def_PauliMixedness_Randomized_Protocol
import Definitions.hex_59.hex_ab.Def_PauliMixedness_Randomized_KrawtCheck

namespace PauliMixedness.Randomized.Aux

/-- One atomic test of Algorithm 1: draw a uniformly random Pauli basis P, measure all
krawtSamples copies in P, and run amplified KrawtCheck (Algorithm 2) on the outcomes,
accepting (Maximally-Mixed) when KrawtCheck says NO. -/
theorem atomic_protocol (N k : ℕ) (Δ β δ : ℝ) :
    ∃ U : PauliProtocol N (krawtSamples N k Δ β δ), ∀ ρ : Operator N,
      ∀ p : Setting N → PMF (Cube N), (∀ P x, mass (p P) x = outcomeMass ρ P x) →
        acceptProbability U ρ =
          1 - ((3 : ℝ)^N)⁻¹ * ∑ P : Setting N, krawtYesProbability (p P) k Δ β δ := by sorry

end PauliMixedness.Randomized.Aux
