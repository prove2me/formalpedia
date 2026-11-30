-- Prove2me | Theorems.hex_b3.hex_6b.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_infinite_of_localField
-- name    : GlobalTheory.CompanionTheory.CyclicCocycle.infinite_of_localField
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:16:51.211096+00:00
-- url     : https://prove2.me/theorems/b36b43b8-b4c6-4974-8a5a-4372afe6a43a
-- title:
--   Cyclic Cocycle: infinite of local Field
-- statement:
--   The Cyclic Cocycle construction uses the infinite of local Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L9-L18

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_05.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCentralizerIdentification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CyclicCocycle

theorem GlobalTheory.CompanionTheory.CyclicCocycle.infinite_of_localField (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Infinite K := by sorry
