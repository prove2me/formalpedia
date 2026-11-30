-- Prove2me | Theorems.hex_8d.hex_39.Thm_TaoFivePrimes_rh_moment_284_287_rounding
-- name    : TaoFivePrimes.rh_moment_284_287_rounding
-- status  : Proved
-- author  : @Johan Mercedes
-- created : 2026-10-27T19:47:33.933642+00:00
-- url     : https://prove2.me/theorems/8d392898-77a4-4dcc-b0a8-19d90ae33d93
-- title:
--   Exact rounded cached Mellin values for moments 284–287
-- statement:
--   For each index $284\le j\le287$, let $C_j$ be the stored integer and let $\widetilde Q_j=3\widetilde N_j/D_j$ denote the cached rational Mellin quadrature rule. Then
--
--   $$
--   C_j\le10^{64}\widetilde Q_j<C_j+1.
--   $$
--
--   This is an exact integer rounding certificate for the rational rule; an enclosure for the true moment is proved separately.
-- source:
--   Derived from the proved all-index Mellin rule and cached integer identity. The theta-jet and Mellin framework is due to sometik179, Prove2Me submission c9908072-d99a-4431-aad8-a72c6352619a, https://prove2.me/submissions/c9908072-d99a-4431-aad8-a72c6352619a; theta/Mellin foundations are due to Gabewhigham. The higher moment numerators are new.

import Definitions.hex_19.hex_c9.Def_TaoFivePrimes_RHExtendedMomentData272to303
import Definitions.hex_40.hex_66.Def_TaoFivePrimes_RHExtendedMomentCachedNumerator

theorem TaoFivePrimes.rh_moment_284_287_rounding : ∀ n : Fin 4,
    let j := 272+12+n.val
    let c := TaoFivePrimes_RHExtendedMomentData272to303.getD (12+n.val) 0
    c*(RHNextMomentInteger.denominator j:ℤ) ≤ 3*(10^64:ℤ)*RHNextMomentCached.numerator j ∧
    3*(10^64:ℤ)*RHNextMomentCached.numerator j < (c+1)*(RHNextMomentInteger.denominator j:ℤ) := by sorry
