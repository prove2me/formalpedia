-- Prove2me | Theorems.hex_c0.hex_d9.Thm_CityMoE_moe_tight
-- name    : CityMoE.moe_tight
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:29:50.565321+00:00
-- url     : https://prove2.me/theorems/c0d9c3a9-fc16-5750-b870-77b118615046
-- title:
--   The monogamy game bound $\cos^2(\pi/8)$ is attained for $n=1$
-- statement:
--   There is a valid strategy $S$ for the $1$-round game with
--
--   $$p_{\mathrm{win}}(S)=\frac12+\frac1{2\sqrt2}=\cos^2(\pi/8).$$
--
--   A witness: $B$ and $C$ trivial, $\rho=|\phi\rangle\langle\phi|$ with $|\phi\rangle=\cos(\pi/8)|0\rangle+\sin(\pi/8)|1\rangle$, and $B^\theta_x=C^\theta_x=[x=0]$ for both $\theta$.
-- source:
--   Tomamichel–Fehr–Kaniewski–Wehner, A monogamy-of-entanglement game with applications to device-independent quantum cryptography, New J. Phys. 15 (2013), https://arxiv.org/abs/1210.4359, Theorem 3 (tightness, n = 1)

import Mathlib
import Definitions.hex_13.hex_9f.Def_CityMoE

namespace CityMoE

open scoped BigOperators Matrix ComplexOrder

/-- **Tightness for one round** (Tomamichel–Fehr–Kaniewski–Wehner 2013, Theorem 3). There is a
strategy for the single-round game with winning probability exactly
`1/2 + 1/(2√2) = cos²(π/8)`: Alice's qubit is in the state `cos(π/8)|0⟩ + sin(π/8)|1⟩`, Bob and
Charlie hold trivial registers and always answer `0`. -/
theorem moe_tight :
    ∃ S : Strategy 1, S.IsValid ∧ S.winProb = 1 / 2 + 1 / (2 * Real.sqrt 2) := by
  sorry

end CityMoE
