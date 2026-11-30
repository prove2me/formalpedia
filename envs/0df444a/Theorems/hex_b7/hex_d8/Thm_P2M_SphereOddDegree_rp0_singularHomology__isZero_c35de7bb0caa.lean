-- Prove2me | Theorems.hex_b7.hex_d8.Thm_P2M_SphereOddDegree_rp0_singularHomology__isZero_c35de7bb0caa
-- name    : P2M_SphereOddDegree_rp0_singularHomology__isZero_c35de7bb0caa
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:43:18.862744+00:00
-- url     : https://prove2.me/theorems/b7d84a32-e4fd-5501-ad2e-3af88fa24c5f
-- title:
--   P2 M Sphere Odd Degree rp0 singular Homology  is Zero c35de7bb0caa: P2 M Sphere Odd Degree rp0 singular Homology  is Zero c35de7bb0caa
-- statement:
--   **Higher singular homology of `RP⁰` vanishes.** For `n ≠ 0`,
--   `Hₙ(RP⁰; ℤ) = 0`, since `RP⁰` is totally disconnected (a point).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnLowDimensional.lean#L67-L70
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnLowDimensional.lean#L67-L70

import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_e8.hex_19.Def_NRR_OddSphereDegree_RPnLowDimensional
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem P2M_SphereOddDegree_rp0_singularHomology__isZero_c35de7bb0caa (n : ℕ) (hn : n ≠ 0) :
    Limits.IsZero ((singularHomologyℤ n).obj (TopCat.of (RP 0))) := by sorry

alias «SphereOddDegree».«rp0_singularHomologyℤ_isZero» := P2M_SphereOddDegree_rp0_singularHomology__isZero_c35de7bb0caa
