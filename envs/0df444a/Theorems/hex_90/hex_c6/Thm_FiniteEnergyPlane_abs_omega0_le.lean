-- Prove2me | Theorems.hex_90.hex_c6.Thm_FiniteEnergyPlane_abs_omega0_le
-- name    : FiniteEnergyPlane.abs_omega0_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T15:59:37.630016+00:00
-- url     : https://prove2.me/theorems/90c697ad-495b-5aa0-8d7f-555807e8bd5f
-- title:
--   A norm bound for the standard symplectic form on R^{2n+2} with the sup norm
-- statement:
--   Let $\omega_0(u,v)=\sum_{k=0}^{n}(u_{2k}v_{2k+1}-u_{2k+1}v_{2k})$ be the standard symplectic form on $\mathbb{R}^{2n+2}$ (with the sign convention of `omega0`), and let $|\cdot|$ be the sup norm. Then for all $u,v\in\mathbb{R}^{2n+2}$,
--   $$|\omega_0(u,v)|\le(2n+2)\,|u|\,|v|.$$
--
--   This elementary bound on the standard symplectic form, and the resulting bound $|\lambda_0(x)v|\le(n+1)|x||v|$ on the Liouville form, is used to estimate symplectic areas and actions of maps into $\mathbb{R}^{2n+2}$ by the sizes of the map and its derivative.
--
--   **Formalization Note.** `V n = Fin (2 * (n + 1)) → ℝ` carries the sup norm; `omega0 u v = dot (j0 u) v` from `Definitions.Def_FiniteEnergyPlane_Setting`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, proof of Theorem 2.1 (pp. 179–181)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- The standard symplectic form on `V n = ℝ^{2n+2}` with the sup norm is bounded:
`|ω₀(u, v)| ≤ (2n + 2) ‖u‖ ‖v‖`. -/
theorem abs_omega0_le {n : ℕ} (u v : V n) : |omega0 u v| ≤ (2 * n + 2) * ‖u‖ * ‖v‖ := by
  sorry

end FiniteEnergyPlane
