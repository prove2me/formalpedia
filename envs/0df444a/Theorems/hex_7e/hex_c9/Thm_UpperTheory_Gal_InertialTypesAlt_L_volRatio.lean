-- Prove2me | Theorems.hex_7e.hex_c9.Thm_UpperTheory_Gal_InertialTypesAlt_L_volRatio
-- name    : UpperTheory.Gal.InertialTypesAlt.L.volRatio
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T02:57:59.848016+00:00
-- url     : https://prove2.me/theorems/7ec91bbe-af05-5ae5-81c3-3cf538b46f80
-- title:
--   L: vol Ratio
-- statement:
--   The L construction uses the vol Ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/VolRatio.lean#L78-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/VolRatio.lean#L78-L179

import Mathlib
import Definitions.hex_33.hex_54.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_MatchSmulAlt
import Definitions.hex_ff.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_VolIdx
import Definitions.hex_63.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_StrictNormal
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_BallSub
import Definitions.hex_08.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ValuationNatCastLeOne
import Definitions.hex_d9.hex_80.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Bridge
import Definitions.hex_db.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_VolRatio
import Theorems.hex_bf.hex_f8.Thm_Formalism_HermitianLatticeCounting_Final_LocalIntegralStructure_volRatio

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain ValuativeRel Matrix GroundTheory.Global GroundTheory.Global.SemiLocal
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc
open GlobalTheory.SmGL hiding iwahori
open PositivityTheory.Rg.Tf.Geo (incFin galFin)
open UpperTheory.V.Published UpperTheory.CBC
open scoped Classical

theorem UpperTheory.Gal.InertialTypesAlt.L.volRatio :
    UpperTheory.Gal.InertialTypesAlt.L.VolRatio := by sorry
