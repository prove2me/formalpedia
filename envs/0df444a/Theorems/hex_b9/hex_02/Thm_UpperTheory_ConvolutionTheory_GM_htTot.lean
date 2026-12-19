-- Prove2me | Theorems.hex_b9.hex_02.Thm_UpperTheory_ConvolutionTheory_GM_htTot
-- name    : UpperTheory.ConvolutionTheory.GM.htTot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:51:18.86636+00:00
-- url     : https://prove2.me/theorems/b902822b-5eff-5f74-b19f-7e07abc08a72
-- title:
--   GM: ht Tot
-- statement:
--   The GM construction uses the ht Tot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/LocHeightDiagPowLe.lean#L38-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/LocHeightDiagPowLe.lean#L38-L100

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_a0.hex_7f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_LocHeightDiagPowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM

theorem UpperTheory.ConvolutionTheory.GM.htTot :
    HtTot := by sorry
