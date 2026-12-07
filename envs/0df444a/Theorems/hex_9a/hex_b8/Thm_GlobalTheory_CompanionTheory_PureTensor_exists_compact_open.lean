-- Prove2me | Theorems.hex_9a.hex_b8.Thm_GlobalTheory_CompanionTheory_PureTensor_exists_compact_open
-- name    : GlobalTheory.CompanionTheory.PureTensor.exists_compact_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:43.926409+00:00
-- url     : https://prove2.me/theorems/9ab8744a-c4a7-5ae8-9c80-cc20d785422d
-- title:
--   Pure Tensor: exists compact open
-- statement:
--   The Pure Tensor construction uses the exists compact open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PureTensorDecompositionLocal.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PureTensorDecompositionLocal.lean#L29-L35

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PureTensor

theorem GlobalTheory.CompanionTheory.PureTensor.exists_compact_open {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] {x : X} {W : Set X} (hW : W ∈ nhds x) :
    ∃ U, IsCompact U ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ W := by sorry
