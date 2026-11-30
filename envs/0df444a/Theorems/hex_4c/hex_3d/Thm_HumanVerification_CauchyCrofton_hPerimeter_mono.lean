-- Prove2me | Theorems.hex_4c.hex_3d.Thm_HumanVerification_CauchyCrofton_hPerimeter_mono
-- name    : HumanVerification.CauchyCrofton.hPerimeter_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:08:40.14933+00:00
-- url     : https://prove2.me/theorems/4c3d3e9a-af78-51f5-a17d-53867d567b33
-- title:
--   Cauchy Crofton: h Perimeter mono
-- statement:
--   **Monotonicity of the Hausdorff perimeter.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/HausdorffMonotonicity.lean#L168-L180
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/HausdorffMonotonicity.lean#L168-L180

import Definitions.hex_e3.hex_e5.Def_HumanVerification_CauchyCrofton_NearestProjection
import Definitions.hex_ae.hex_1c.Def_HumanVerification_CauchyCrofton_HausdorffMonotonicity
set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.hPerimeter_mono {K L : Body}
    (hKL : (K : Set Point2) ⊆ (L : Set Point2)) :
    hPerimeter K ≤ hPerimeter L := by sorry
