-- Prove2me | Theorems.hex_da.hex_bd.Thm_FQFT_regularized_propagator_kernel_limit
-- name    : FQFT.regularized_propagator_kernel_limit
-- status  : Proved
-- author  : @LG
-- created : 2026-12-01T13:07:09.748838+00:00
-- url     : https://prove2.me/theorems/dabd8b99-7fc3-552b-9cff-873c74a3dd31
-- title:
--   Proper-time representation of the regulated scalar propagator
-- statement:
--   Let $q>0$ be a positive Euclidean inverse-propagator denominator and let $\Lambda>0$ be the FQFT scale. For each real $T$, define
--
--   $$
--   P_T(q,\Lambda)=\frac{1}{\Lambda^2}\int_1^T
--   \exp\!\left(-\tau\frac{q}{\Lambda^2}\right)d\tau.
--   $$
--
--   As $T\to+\infty$, this truncated proper-time integral tends to
--
--   $$
--   \frac{\exp(-q/\Lambda^2)}{q}.
--   $$
--
--   This is the real Euclidean scalar-kernel identity underlying the proper-time propagator in Moffat (1998), Eq. (98), after omitting the common factor $-i$.
-- source:
--   J. W. Moffat, “Beyond the Standard Model,” arXiv:hep-ph/9802228v3 (1998), §III, Eq. (98), p. 15: https://arxiv.org/abs/hep-ph/9802228v3

import Mathlib
import Definitions.hex_80.hex_e6.Def_FQFT_proper_time_kernel

import Mathlib
import Definitions.hex_80.hex_e6.Def_FQFT_proper_time_kernel

namespace FQFT

theorem regularized_propagator_kernel_limit (q Λ : ℝ) (hq : 0 < q) (hΛ : 0 < Λ) :
    Filter.Tendsto (fun T : ℝ => truncatedProperTimeKernel q Λ T)
      Filter.atTop (nhds (regularizedKernel q Λ)) := by
  sorry

end FQFT
