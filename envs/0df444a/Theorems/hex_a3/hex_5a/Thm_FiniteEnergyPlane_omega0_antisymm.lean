-- Prove2me | Theorems.hex_a3.hex_5a.Thm_FiniteEnergyPlane_omega0_antisymm
-- name    : FiniteEnergyPlane.omega0_antisymm
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T16:14:57.288325+00:00
-- url     : https://prove2.me/theorems/a35a23d8-686a-5861-89eb-b637b505708a
-- title:
--   The standard symplectic form on R^{2n+2} is antisymmetric
-- statement:
--   Let $\omega_0(u,v)=\sum_{k=0}^{n}(u_{2k}v_{2k+1}-u_{2k+1}v_{2k})$ be the standard symplectic form on $\mathbb{R}^{2n+2}$ (with the sign convention of `omega0`). Then for all $u,v\in\mathbb{R}^{2n+2}$,
--   $$\omega_0(u,v)=-\omega_0(v,u).$$
--
--   Antisymmetry is the property of $\omega_0$ needed whenever it is pulled back by a map and integrated as a two-form, for instance to apply Stokes' formula with $d\lambda_0=\omega_0$.
--
--   **Formalization Note.** `V n = Fin (2 * (n + 1)) → ℝ`; `omega0 u v = dot (j0 u) v` from `Definitions.Def_FiniteEnergyPlane_Setting`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, proof of Theorem 2.1 (pp. 179–181)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- The standard symplectic form `ω₀` on `V n = ℝ^{2n+2}` is antisymmetric. -/
theorem omega0_antisymm {n : ℕ} (u v : V n) : omega0 u v = -omega0 v u := by
  sorry

end FiniteEnergyPlane
