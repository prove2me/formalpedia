-- Prove2me | Theorems.hex_bc.hex_cc.Thm_UpperTheory_Gal_Join_jacNorm
-- name    : UpperTheory.Gal.Join.jacNorm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T03:40:27.618648+00:00
-- url     : https://prove2.me/theorems/bccceeb5-ad8f-5b2d-82f3-3be378251a25
-- title:
--   Join: jac Norm
-- statement:
--   The Join construction uses the jac Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/JacobianTraceQuotients/JacNorm.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/JacobianTraceQuotients/JacNorm.lean#L10-L21

import Definitions.hex_91.hex_47.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_TraceQuot
import Definitions.hex_ae.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityNormalizedBorelJacquetUn
import Definitions.hex_4e.hex_60.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_JacNorm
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
open scoped Classical

theorem UpperTheory.Gal.Join.jacNorm :
    UpperTheory.Gal.Join.JacNorm := by sorry
