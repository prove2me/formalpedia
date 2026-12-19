-- Prove2me | Theorems.hex_b1.hex_63.Thm_UpperTheory_Gal_InertialTypesAlt_G_normLoc
-- name    : UpperTheory.Gal.InertialTypesAlt.G.normLoc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T03:50:58.250177+00:00
-- url     : https://prove2.me/theorems/b1639b06-15cb-5538-b2bb-ebe3145f9ee9
-- title:
--   G: norm Loc
-- statement:
--   The G construction uses the norm Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PowerMatchingTraces/NormLoc.lean#L100-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PowerMatchingTraces/NormLoc.lean#L100-L139

import Definitions.hex_c2.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_MatchPowAlt
import Definitions.hex_d3.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_NormTriv
import Definitions.hex_12.hex_76.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_Places
import Definitions.hex_51.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_SelmerRankBoundLaurent
import Definitions.hex_02.hex_1e.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_99.hex_21.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialFinite
import Definitions.hex_13.hex_37.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalAdEq
import Definitions.hex_ac.hex_74.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_NormLoc
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1 Formalism.BasicNotions GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open Formalism.L2.Host UpperTheory.V.Published UpperTheory.CBC
open scoped Classical
open UpperTheory.Gal.InertialTypesAlt.G
open UpperTheory.Gal.InertialTypesAlt.G.NL GroundTheory.Global.AdeleBaseChange PositivityTheory.Rg.Tf.Loc
open scoped NumberField.AdeleRing

theorem UpperTheory.Gal.InertialTypesAlt.G.normLoc :
    UpperTheory.Gal.InertialTypesAlt.G.NormLoc := by sorry
