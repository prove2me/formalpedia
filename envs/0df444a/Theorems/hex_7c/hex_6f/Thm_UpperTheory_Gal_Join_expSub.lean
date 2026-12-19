-- Prove2me | Theorems.hex_7c.hex_6f.Thm_UpperTheory_Gal_Join_expSub
-- name    : UpperTheory.Gal.Join.expSub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T09:56:21.639958+00:00
-- url     : https://prove2.me/theorems/7c6fbca6-53f8-5edd-a81b-82cab5afc01e
-- title:
--   Join: exp Sub
-- statement:
--   The Join construction uses the exp Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/JacobianTraceQuotients/ExpSub.lean#L19-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/JacobianTraceQuotients/ExpSub.lean#L19-L69

import Definitions.hex_ff.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameParahoricRepSplitsAsProduct
import Definitions.hex_91.hex_47.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_TraceQuot
import Definitions.hex_6c.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_OfSupportHolds
import Definitions.hex_11.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTorusEigenformOfCompactTorusEigenvectorStatement
import Definitions.hex_5f.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFinitenessStatement
import Definitions.hex_cb.hex_40.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_SubQuot
import Definitions.hex_76.hex_20.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_QuotEmb
import Definitions.hex_f2.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_ExpSub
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

theorem UpperTheory.Gal.Join.expSub :
    UpperTheory.Gal.Join.ExpSub := by sorry
