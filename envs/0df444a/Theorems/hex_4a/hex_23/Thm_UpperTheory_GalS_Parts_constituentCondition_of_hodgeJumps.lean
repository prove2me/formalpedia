-- Prove2me | Theorems.hex_4a.hex_23.Thm_UpperTheory_GalS_Parts_constituentCondition_of_hodgeJumps
-- name    : UpperTheory.GalS.Parts.constituentCondition_of_hodgeJumps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:56:52.819978+00:00
-- url     : https://prove2.me/theorems/4a23947a-fcfb-5a60-81e1-3e4d0bd496d7
-- title:
--   Parts: constituent Condition of hodge Jumps
-- statement:
--   The Parts construction uses the constituent Condition of hodge Jumps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/ConstituentConditionAtDistinguishedPrime.lean#L172-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/ConstituentConditionAtDistinguishedPrime.lean#L172-L194

import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsGiveDimension
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisLocalWeights
import Definitions.hex_98.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisLocalWeightsDeRham
import Definitions.hex_8a.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_GoodRCongr
import Definitions.hex_b9.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SplitBCOfGalIso
import Definitions.hex_bb.hex_73.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_DistinctAbsIrredConstituents
import Definitions.hex_ac.hex_bc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TraceOfCharpoly
import Definitions.hex_0a.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_ConstituentConditionAtDistinguishedPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open UpperTheory UpperTheory.GalS UpperTheory.GalS.Parts
open UpperTheory.GalS GlobalTheory.NRows GlobalTheory.AbsIrrConstituents Pointwise

theorem UpperTheory.GalS.Parts.constituentCondition_of_hodgeJumps (D : D7) (ht : SumRepresentations.tie0 D) (i : D.nd.Loc)
    (r : D.nd.X i → (Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* GL (Fin D.R.nV) (D.nd.O i))) (hg : GoodR D.nd i r)
    (hon : ∀ x, ∀ w ∈ placesOver D.host.E (D.nd.l i), D.naut.IsdRW i (mapRep (iotaOQ D.nd D.naut i) (r x)) w ∧
      ∀ τ, InducesW D.nd i τ w → D.naut.jumpsW i (mapRep (iotaOQ D.nd D.naut i) (r x)) τ = D.naut.locAutHodgeTateWeightsLevelZero i τ) :
    DistinctAbsIrredConstituents D.nd i r := by sorry
