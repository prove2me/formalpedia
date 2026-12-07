-- Prove2me | Theorems.hex_81.hex_51.Thm_GlobalTheory_CompanionTheory_GJOne_selfDualMeasure_eq_of_isStd
-- name    : GlobalTheory.CompanionTheory.GJOne.selfDualMeasure_eq_of_isStd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:32.594609+00:00
-- url     : https://prove2.me/theorems/81514622-fce5-5b47-bd30-985a74f2a11d
-- title:
--   GJOne: self Dual Measure eq of is Std
-- statement:
--   The GJOne construction uses the self Dual Measure eq of is Std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultHaarConstToRealNeZero.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultHaarConstToRealNeZero.lean#L13-L15

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_47.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultHaarConstToRealNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJOne
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GJOne.selfDualMeasure_eq_of_isStd {ψ : AddChar F Circle} (hψ : IsStd ψ) :
    selfDualMeasure ψ = haarIntegers F := by sorry
