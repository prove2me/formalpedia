-- Prove2me | Theorems.hex_7c.hex_b5.Thm_RenyiGapFreeGirth_proposition_6_4
-- name    : RenyiGapFreeGirth.proposition_6_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:42.70707+00:00
-- url     : https://prove2.me/theorems/7cb5f858-17d1-51d1-a342-ff0a87d34102
-- title:
--   Proposition 6.4 (A small normalized trace): $\tau_n(R)\le\alpha_2+\alpha_\infty<2^{1-t}$ and $(D+1)\tau_n(I_n-F^2)<\delta$
-- statement:
--   For the parameters (108) (any $p_0>0$, integer $r\ge1$), $\tau_n(R)\le\alpha_2+\alpha_\infty<2^{1-t}$ and $(D+1)\tau_n(I_n-F^2)<\delta$ (127).
--
--   Differences from the source:
--   - encoding: σ_d through the basis (114) of A_D → uniform measure on the unit sphere of ℝ^{ordered pairs s≠t}, mapped by A_st = ((x_st+x_ts)+i(x_st−x_ts))/2; reason: another orthonormal basis of A_D; the uniform measure on the HS sphere does not depend on the basis
--   - encoding: Tr ρ² and τ_n of complex matrices (real numbers) → real part of the complex trace; reason: the traces are real; the real part is the value
--   - encoding: matrix indices fixed by the lexicographic orders of S, W, legs and vertices → index types Fin r → S and legs → V_ℓ without an order; reason: no conclusion depends on the order of an orthonormal basis
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Proposition 6.4, p. 33

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_a7.hex_be.Def_RenyiGapFreeGirth_Filter

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Proposition 6.4 (A small normalized trace)**, arXiv:2610.06533v1, p. 33.
For the parameters (108) (any `p₀ > 0`, `r ≥ 1`), `τₙ(R) ≤ α₂ + α_∞ < 2^{1−t}` and
`(D + 1)τₙ(Iₙ − F²) < δ` (127). -/
theorem proposition_6_4 (p0 : ℝ) (hp0 : 0 < p0) (r : ℕ) (hr : 1 ≤ r) :
    (ntr (Rmain p0 r)).re ≤ alpha2 p0 r + alphaInf p0 r ∧
    alpha2 p0 r + alphaInf p0 r < (2 : ℝ) ^ ((1 : ℤ) - (tPar p0 r : ℤ)) ∧
    ((Dpar r : ℝ) + 1) * (ntr (1 - Fmain p0 r * Fmain p0 r)).re < deltaPar p0 r := by sorry

end RenyiGapFreeGirth
