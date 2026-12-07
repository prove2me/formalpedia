-- Prove2me | Theorems.hex_b5.hex_72.Thm_GlobalTheory_PartUnitary_frobEig_openB_and_norm_one_of_isBCV
-- name    : GlobalTheory.PartUnitary.frobEig_openB_and_norm_one_of_isBCV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:45:54.523205+00:00
-- url     : https://prove2.me/theorems/b5729563-acca-5320-92d6-e4a150f81be1
-- title:
--   Part Unitary: frob Eig open B and norm one of is BCV
-- statement:
--   The Part Unitary construction uses the frob Eig open B and norm one of is BCV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/PartFrobEigNormO.lean#L11-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/PartFrobEigNormO.lean#L11-L59

import Definitions.hex_73.hex_1b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_PartFrobEigNormO
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_9d.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AllCuspidalOpenBound
import Definitions.hex_8c.hex_39.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PartFrobEigNormO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.PartUnitary

theorem GlobalTheory.PartUnitary.frobEig_openB_and_norm_one_of_isBCV : ∀ (D : D7), SumRepresentations.tie0 D → _root_.Formalism.MainNotions.SumRepresentations.adm7_alt D → ∀ (i : D.nd.Loc) (P : D.naut.AV i)
    (Pa : List (Part D.naut.CG)), IsBCV D.nd D.naut i P Pa → ∀ p ∈ Pa, ∀ w : PlE D.host,
    D.naut.unr (D.naut.locG p.π w) → ∀ α ∈ D.naut.frobEig (D.naut.locG p.π w), UpperTheory.GalN.OpenB (Formalism.ConjugateSelfDual.normV w) α ∧ (p.a = 1 → ‖α‖ = 1) := by sorry
