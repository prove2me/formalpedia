-- Prove2me | Theorems.hex_50.hex_1c.Thm_SmallAngleCliffT_eq_27
-- name    : SmallAngleCliffT.eq_27
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:41.813499+00:00
-- url     : https://prove2.me/theorems/501c903e-d6bb-5f75-842f-16f7860ebff1
-- title:
--   Eq. (27): with vanishing cross term, $\mathcal Z_\theta$ is a linear combination of twirls and Pauli channels with coefficients (28)–(30)
-- statement:
--   Let $\theta\in\mathbb R$ and let $U_i\in SU(2)$, $i$ in a finite index set, have top-left entries $u_i=r_ie^{i\varphi_i}$ with $r_i\ge0$. Let $c_i\in\mathbb R$ be coefficients whose cross-term coefficient vanishes,
--   $$c_\times=\sum_ic_i\,\frac{i\,r_i^2\sin2\varphi_i}2-\frac{i\sin2\theta}2=0\qquad(31).$$
--   Then for every $2\times2$ complex matrix $\rho$,
--   $$\mathcal Z_\theta(\rho)=\sum_ic_i\,\mathcal T_{U_i}(\rho)+c_I\rho+c_XX\rho X+c_YY\rho Y+c_ZZ\rho Z\qquad(27)$$
--   with $c_I=\cos^2\theta-\sum_ic_ir_i^2\cos^2\varphi_i$, $c_X=c_Y=\sum_ic_i\frac{r_i^2-1}2$, $c_Z=\sin^2\theta-\sum_ic_ir_i^2\sin^2\varphi_i$ (Eqs. (28)–(30)).
--
--   So the exact rotation channel is a linear combination of twirled unitaries and Pauli channels.
--
--   Differences from the source:
--   - encoding: identity of channels Z_θ = Σ c_i T_{U_i} + c_I id + c_X X·X + c_Y Y·Y + c_Z Z·Z → the identity applied to every 2×2 complex matrix ρ; reason: channels are linear maps on 2×2 matrices, so equality of channels is equality at every ρ
--   - encoding: R_Z(θ) = e^{iθZ} → diag(e^{iθ}, e^{−iθ}); reason: Z = diag(1, −1), so the two matrices are equal
--   - encoding: c_X and c_Y with c_X = c_Y → one coefficient c_X used for both XρX and YρY; reason: Eq. (29) sets them equal
-- source:
--   Bothe, Sünderhauf, Witham, Campbell, Blunt, arXiv:2605.31544v2, Eq. (27) (Section IV B 1), p. 9

import Mathlib
import Definitions.hex_bd.hex_b0.Def_SmallAngleCliffT_Basic
import Definitions.hex_48.hex_a3.Def_SmallAngleCliffT_Coefficients

set_option autoImplicit false

namespace SmallAngleCliffT

/-- Eq. (27) with Eqs. (28)–(31) (arXiv:2605.31544v2, Section IV B 1, pp. 9–10). Let `U_i`,
`i ∈ ι` finite, be `SU(2)` unitaries with top-left entries `u_i = r_i e^{iφ_i}` (`r_i ≥ 0`), and let
`c_i` be real coefficients whose cross-term coefficient `c_×` (Eq. (31)) vanishes. Then for every
real `θ` and every `2 × 2` complex matrix `ρ`,
`Z_θ(ρ) = Σ_i c_i T_{U_i}(ρ) + c_I ρ + c_X XρX + c_Y YρY + c_Z ZρZ`
with `c_I`, `c_X = c_Y`, `c_Z` given by Eqs. (28)–(30). -/
theorem eq_27 {ι : Type*} [Fintype ι] (θ : ℝ) (U : ι → Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (r φ c : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hU : ∀ i, (U i : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (r i : ℂ) * Complex.exp ((φ i : ℂ) * Complex.I))
    (hcross : lccCCross θ r φ c = 0) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    rotChannel θ ρ =
      (∑ i, (c i : ℂ) • twirl (U i) ρ) + (lccCI θ r φ c : ℂ) • ρ +
        (lccCX r c : ℂ) • (pauliX * ρ * pauliX) + (lccCX r c : ℂ) • (pauliY * ρ * pauliY) +
        (lccCZ θ r φ c : ℂ) • (pauliZ * ρ * pauliZ) := by sorry

end SmallAngleCliffT
