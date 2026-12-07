-- Prove2me | Theorems.hex_8c.hex_e6.Thm_GlobalTheory_CompanionTheory_SplitSmooth_iwahori
-- name    : GlobalTheory.CompanionTheory.SplitSmooth.iwahori
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:40:01.030565+00:00
-- url     : https://prove2.me/theorems/8ce6b4f5-72a3-52f7-94d9-5994c76293c3
-- title:
--   Split Smooth: iwahori
-- statement:
--   The Split Smooth construction uses the iwahori property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitSmoothnessHypothesis.lean#L202-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitSmoothnessHypothesis.lean#L202-L210

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Definitions.hex_8b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenKerOfContinuous
import Definitions.hex_81.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitSmoothnessHypothesis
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
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitSmooth
open GlobalTheory.CompanionTheory.SplitRep GlobalTheory.CompanionTheory.SplitPi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SplitSmooth.iwahori (u : GL (Fin 2) F) (a e : Fˣ) (ha : (a : F) = u.val 0 0)
    (he : (e : F) = u.val 1 1 - u.val 0 1 * u.val 1 0 / u.val 0 0) :
    u = lo (u.val 1 0 / u.val 0 0) * dg2 a e * uni2 (u.val 0 1 / u.val 0 0) := by sorry
