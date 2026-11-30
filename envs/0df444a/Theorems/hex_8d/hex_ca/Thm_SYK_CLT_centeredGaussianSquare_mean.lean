-- Prove2me | Theorems.hex_8d.hex_ca.Thm_SYK_CLT_centeredGaussianSquare_mean
-- name    : SYK.CLT.centeredGaussianSquare_mean
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:24.926579+00:00
-- url     : https://prove2.me/theorems/8dcaa2e1-5527-5779-9275-393759f921bb
-- title:
--   CLT: centered Gaussian Square mean
-- statement:
--   The CLT construction uses the centered Gaussian Square mean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianQuadraticObservable.lean#L34-L41
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianQuadraticObservable.lean#L34-L41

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

theorem SYK.CLT.centeredGaussianSquare_mean :
    (∫ x, centeredGaussianSquare x ∂gaussianReal 0 1) = 0 := by sorry
