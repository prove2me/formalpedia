-- Prove2me | Theorems.hex_4a.hex_a2.Thm_SYK_CLT_centeredGaussianSquare_measurable
-- name    : SYK.CLT.centeredGaussianSquare_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:08.095544+00:00
-- url     : https://prove2.me/theorems/4aa27dc7-022e-5192-9b98-3e7d3982bdd1
-- title:
--   CLT: centered Gaussian Square measurable
-- statement:
--   Measurability of the centered variance-one Gaussian square.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianQuadraticObservable.lean#L29-L32
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianQuadraticObservable.lean#L29-L32

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.centeredGaussianSquare_measurable :
    Measurable centeredGaussianSquare := by sorry
