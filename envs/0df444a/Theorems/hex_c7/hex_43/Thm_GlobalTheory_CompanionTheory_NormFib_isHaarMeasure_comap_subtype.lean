-- Prove2me | Theorems.hex_c7.hex_43.Thm_GlobalTheory_CompanionTheory_NormFib_isHaarMeasure_comap_subtype
-- name    : GlobalTheory.CompanionTheory.NormFib.isHaarMeasure_comap_subtype
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:05.689476+00:00
-- url     : https://prove2.me/theorems/c7439356-8b7f-5f11-ab7c-cfd40bacc534
-- title:
--   Norm Fib: is Haar Measure comap subtype
-- statement:
--   The Norm Fib construction uses the is Haar Measure comap subtype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsHaarMeasureComapSubtype.lean#L19-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsHaarMeasureComapSubtype.lean#L19-L45

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_bb.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormImageNeighbourhoodEventually
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHaarMeasureComapSubtype
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormFib
variable {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [MeasurableSpace A]
  [BorelSpace A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [MeasurableSpace B]
  [BorelSpace B] [LocallyCompactSpace B] [SecondCountableTopology B]

theorem GlobalTheory.CompanionTheory.NormFib.isHaarMeasure_comap_subtype {R : Subgroup B} (ho : IsOpen (R : Set B)) (ν : Measure B)
    [ν.IsHaarMeasure] : (Measure.comap (Subtype.val : R → B) ν).IsHaarMeasure := by sorry
