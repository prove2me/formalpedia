-- Prove2me | Theorems.hex_a3.hex_c1.Thm_GlobalTheory_TypeLeaf_tame_fixed_of_type_alt
-- name    : GlobalTheory.TypeLeaf.tame_fixed_of_type_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:47:23.847007+00:00
-- url     : https://prove2.me/theorems/a3c10ec8-427c-5f7b-94c3-abfecb9eec89
-- title:
--   Type Leaf: tame fixed of type alt
-- statement:
--   The Type Leaf construction uses the tame fixed of type alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TameFixedOfType.lean#L17-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TameFixedOfType.lean#L17-L68

import Definitions.hex_2b.hex_40.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TameAnyAtOfIsConjPl
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
import Definitions.hex_86.hex_84.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AdmissibleResidualTameEigenvalues
import Definitions.hex_88.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TameFixedOfType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.TypeLeaf
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.TameLabels

theorem GlobalTheory.TypeLeaf.tame_fixed_of_type_alt : ∀ D : D7, WildOne D → _root_.UpperTheory.GalS.GalAwayN D → FrobDense D → ∀ (i : D.nd.Loc) (π : D.naut.CG D.R.r) (ρ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* GL (Fin D.R.r) (D.nd.O i)), D.naut.csd π → D.naut.ralg π → _root_.UpperTheory.GalS.FullLabS D [⟨D.R.r, π, 1⟩] → IsRepOfSig D.nd D.naut i [⟨D.R.r, π, 1⟩] ρ → ∀ k : Fin 2, D.nd.l i ≠ D.host.g k → TameFixed D i [⟨D.R.r, π, 1⟩] ρ k := by sorry
