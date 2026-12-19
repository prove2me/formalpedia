-- Prove2me | Theorems.hex_51.hex_f4.Thm_UpperTheory_Gal_Join_locGal
-- name    : UpperTheory.Gal.Join.locGal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T02:57:59.581435+00:00
-- url     : https://prove2.me/theorems/51f40f28-b7d4-5019-9392-0881bbd21b4c
-- title:
--   Join: loc Gal
-- statement:
--   The Join construction uses the loc Gal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/JacobianTraceQuotients/LocGal.lean#L140-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/JacobianTraceQuotients/LocGal.lean#L140-L170

import Definitions.hex_38.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_ElemPairJ
import Definitions.hex_ea.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_PlaceData
import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLinearEquivAddHaarLocalFieldStatement
import Definitions.hex_12.hex_76.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_Places
import Definitions.hex_39.hex_98.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_LocGal
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter ValuativeRel
open GroundTheory.Global GroundTheory.Global.SemiLocal
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Loc GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open UpperTheory.Gal.LocD UpperTheory.Gal.InertialTypesAlt.G UpperTheory.Gal.Join
open PositivityTheory.Rg.Tf.Geo
open scoped Classical NNReal ENNReal Pointwise
open scoped Valued

theorem UpperTheory.Gal.Join.locGal :
    UpperTheory.Gal.Join.LocGal := by sorry
