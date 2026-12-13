-- Prove2me | Theorems.hex_a7.hex_c0.Thm_ElliottHalberstam_norm_sum_typeI_le_aux
-- name    : ElliottHalberstam.norm_sum_typeI_le_aux
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:41:58.126258+00:00
-- url     : https://prove2.me/theorems/a7c075c2-a867-5463-8bc3-8b2619cf7b48
-- title:
--   The second type I sum of Vaughan's identity
-- statement:
--   For a non-principal Dirichlet character $\chi$ modulo $q \ge 1$ and $U, V, N \in \mathbb{N}$,
--   $$\Big|\sum_{n=1}^{N}(\mu_{\le U} * \Lambda_{\le V} * \zeta)(n)\,\chi(n)\Big| \le U\,q\sum_{e=1}^{V}\Lambda(e),$$
--   where $f_{\le U}$ is $f$ restricted to $n \le U$, $\zeta \equiv 1$, and $*$ is Dirichlet convolution.
--
--   _Role:_ bounds the other type I term of Vaughan's identity.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/TypeI.lean#L125-L167

import Mathlib
import Definitions.hex_7e.hex_84.Def_EH_TypeI

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
variable {q : ℕ}

theorem ElliottHalberstam.norm_sum_typeI_le_aux [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (U V N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * low Λ V *
        (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q)‖ ≤
      U * (q * ∑ e ∈ Ioc 0 V, Λ e) := by sorry
