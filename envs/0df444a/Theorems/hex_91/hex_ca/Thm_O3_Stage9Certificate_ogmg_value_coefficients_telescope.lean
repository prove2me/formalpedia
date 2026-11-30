-- Prove2me | Theorems.hex_91.hex_ca.Thm_O3_Stage9Certificate_ogmg_value_coefficients_telescope
-- name    : O3.Stage9Certificate.ogmg_value_coefficients_telescope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:29:10.397612+00:00
-- url     : https://prove2.me/theorems/91cad66f-6af9-5945-b298-97ee6b25ebea
-- title:
--   Stage9 Certificate: ogmg value coefficients telescope
-- statement:
--   Exact telescoping of the function-value coefficients.  No monotonicity or
--   theta equation is needed: only the source normalization `kappa_0 = 1`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Certificate.lean#L53-L109
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Certificate.lean#L53-L109

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
set_option autoImplicit true
open O3
open O3.Stage9Certificate

theorem O3.Stage9Certificate.ogmg_value_coefficients_telescope (n : ℕ) (kappa psi : ℕ → ℝ)
    (hkappa0 : kappa 0 = 1) :
    (∑ i ∈ Finset.range n,
        kappa (i + 1) * (psi i - psi (i + 1))) +
      (∑ i ∈ Finset.range n,
        ogmgDelta kappa i * (psi n - psi i)) + psi n = psi 0 := by sorry
