-- Prove2me | Theorems.hex_93.hex_0c.Thm_ElliottHalberstam_norm_sum_typeI_le
-- name    : ElliottHalberstam.norm_sum_typeI_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:41:35.575645+00:00
-- url     : https://prove2.me/theorems/930ce911-e694-5c17-b595-ac46bb4d4a3c
-- title:
--   The first type I sum of Vaughan's identity
-- statement:
--   For a non-principal Dirichlet character $\chi$ modulo $q \ge 1$ and $U, N \in \mathbb{N}$,
--   $$\Big|\sum_{n=1}^{N} (\mu_{\le U} * \log)(n)\,\chi(n)\Big| \le U\,q\,\log N,$$
--   where $\mu_{\le U}$ is the Möbius function restricted to $n \le U$ and $*$ is Dirichlet convolution.
--
--   _Role:_ bounds one of the two type I terms of Vaughan's identity.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/TypeI.lean#L56-L100

import Mathlib
import Definitions.hex_7e.hex_84.Def_EH_TypeI

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
variable {q : ℕ}

theorem ElliottHalberstam.norm_sum_typeI_le [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (U N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * log) n : ℂ) * χ (n : ZMod q)‖ ≤
      U * (q * Real.log N) := by sorry
