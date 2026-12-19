-- Prove2me | Theorems.hex_4f.hex_e6.Thm_UpperTheory_ConvolutionTheory_GM_sphEx
-- name    : UpperTheory.ConvolutionTheory.GM.sphEx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:50:42.587401+00:00
-- url     : https://prove2.me/theorems/4fe690c3-16b2-54e5-84fb-9196bd51df0e
-- title:
--   GM: sph Ex
-- statement:
--   The GM construction uses the sph Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/PolyMem.lean#L26-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/PolyMem.lean#L26-L48

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_54.hex_23.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_PolyMem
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

theorem UpperTheory.ConvolutionTheory.GM.sphEx :
    SphEx := by sorry
