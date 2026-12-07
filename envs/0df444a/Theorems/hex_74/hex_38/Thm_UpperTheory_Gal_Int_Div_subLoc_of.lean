-- Prove2me | Theorems.hex_74.hex_38.Thm_UpperTheory_Gal_Int_Div_subLoc_of
-- name    : UpperTheory.Gal.Int.Div.subLoc_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:35:50.379986+00:00
-- url     : https://prove2.me/theorems/74382d8c-7236-5be8-8960-1c378256855d
-- title:
--   Div: sub Loc of
-- statement:
--   The Div construction uses the sub Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/ZetaCharacterDivisibility/PSubLoc.lean#L17-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/ZetaCharacterDivisibility/PSubLoc.lean#L17-L42

import Mathlib
import Definitions.hex_61.hex_58.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_PhiOfDivOf
import Definitions.hex_4a.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLDirectSumPotSemistableStatement
import Definitions.hex_47.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SplitLineSubtraction_PWDFacts
import Definitions.hex_5f.hex_30.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_PSubLoc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.HeckeGal GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.RoadWGeo
open Formalism.MainNotions.SumRepresentations.At (sumRep)
open GlobalTheory.TripleGal (rk1)
open UpperTheory.V.Af (FrobEig algSat RepIso)
open UpperTheory.Gal.TP.Sub (Cl Above unrPol)
open UpperTheory.Gal.crystallineComparison (GenericMul rootPol)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.BlockSum (blockRep)
open PositivityTheory.AutomorphicGaloisHodgeTate.Div (DivWCoreLac SenWLac HTLac IsSSMat)
open UpperTheory.Gal.Int.Div

theorem UpperTheory.Gal.Int.Div.subLoc_of :
    SubSplit → InFacts → LocConj → LocSum → JumpCard → SubLoc := by sorry
