-- Prove2me | Theorems.hex_8f.hex_f6.Thm_SimpleOmega94_matMulExp_le_nine_quarters
-- name    : SimpleOmega94.matMulExp_le_nine_quarters
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T06:25:26.00502+00:00
-- url     : https://prove2.me/theorems/8ff6c433-b64a-5a28-843f-a234e793b0fc
-- title:
--   Tensor-rank matrix multiplication exponent $\omega_F \le 9/4$ over every field
-- statement:
--   Let $F$ be an arbitrary field (finite or infinite, of any characteristic), and let $\omega_F := \inf_{n \ge 2} \frac{\log R_F(\langle n, n, n \rangle)}{\log n}$ denote the tensor-rank exponent of square matrix multiplication over $F$. Then
--
--   $$
--   \omega_F \le \frac{9}{4}.
--   $$
--
--   This provides the upper-bound half of $\omega_F = 9/4$ in the tensor-rank model over every field, formulated via Strassen's asymptotic spectrum and univariate polynomial multiplication profiles.
-- source:
--   Simple proof of omega_F = 9/4 (Section 2, Theorem 2.2: k-star bound at k=3)

import Definitions.hex_f6.hex_7f.Def_mme_omega

set_option autoImplicit false

universe u

namespace SimpleOmega94

theorem matMulExp_le_nine_quarters (F : Type u) [Field F] :
    MME.matMulExp F ≤ (9 : ℝ) / 4 := by
  sorry

end SimpleOmega94
