-- Prove2me | Theorems.hex_d7.hex_ea.Thm_GlobalTheory_EigenPoint_isSSRep_of_mem_twList
-- name    : GlobalTheory.EigenPoint.isSSRep_of_mem_twList
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:31:16.298248+00:00
-- url     : https://prove2.me/theorems/d7ea8989-6ae8-5782-a6a0-e8bd2ec016d5
-- title:
--   Eigen Point: is SSRep of mem tw List
-- statement:
--   The Eigen Point construction uses the is SSRep of mem tw List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/TwListSs.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/TwListSs.lean#L18-L23

import Definitions.hex_2c.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_HeckeCharacterEqualityOfRealisation
import Definitions.hex_8e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConclusionG6OfAllParts
import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
import Definitions.hex_a7.hex_01.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TwListSs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigenPoint
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
variable (D : D7) (i : D.nd.Loc)

theorem GlobalTheory.EigenPoint.isSSRep_of_mem_twList (Pa : List (Part D.naut.CG))
    (R : ∀ k : Fin Pa.length, G D.host.E D.nd.Om →* GL (Fin (Pa.get k).a) (Qbar (D.nd.l i)))
    (hR : ∀ k, UpperTheory.GalS.IsStringRepN D i (Pa.get k) (R k)) : ∀ p ∈ twList D i Pa R, IsSSRep p.2 := by sorry
