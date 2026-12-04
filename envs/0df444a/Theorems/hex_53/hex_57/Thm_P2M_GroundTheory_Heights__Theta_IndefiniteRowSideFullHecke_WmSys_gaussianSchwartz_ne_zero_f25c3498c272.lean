-- Prove2me | Theorems.hex_53.hex_57.Thm_P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_gaussianSchwartz_ne_zero_f25c3498c272
-- name    : P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_gaussianSchwartz_ne_zero_f25c3498c272
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:46.304459+00:00
-- url     : https://prove2.me/theorems/5357a0ff-49b8-56d7-bf62-f77fcdeac623
-- title:
--   P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys gaussian Schwartz ne zero f25c3498c272: P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys gaussian Schwart
-- statement:
--   The P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys gaussian Schwartz ne zero f25c3498c272 construction uses the P2 M Ground Theory Heights  Theta Indefinite Row Side Full Hecke Wm Sys gaussian Schwartz ne zero f25c3498c272 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/ExistsInverseFontaineElementMemFilNegOne.lean#L635-L639
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/ExistsInverseFontaineElementMemFilNegOne.lean#L635-L639

import Mathlib
import Definitions.hex_0d.hex_1f.Def_GroundTheory_AutomorphicForms_HermitianSpaces
import Definitions.hex_f0.hex_40.Def_GroundTheory_HeightsAndTheta_Theta_GaussianExample
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_99.hex_fa.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_ExistsInverseFontaineElementMemFilNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke.WmSys
open GroundTheory.Automorphic GroundTheory.Heights₂.Theta MeasureTheory TensorProduct NumberField
open scoped NNReal ENNReal SchwartzMap NumberField.AdeleRing
noncomputable section

theorem P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_gaussianSchwartz_ne_zero_f25c3498c272 :
    (GroundTheory.Global.gaussianSchwartz (EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) → ℂ) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IndefiniteRowSideFullHecke».«WmSys».«gaussianSchwartz_ne_zero» := P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_gaussianSchwartz_ne_zero_f25c3498c272
