-- Prove2me | Theorems.hex_73.hex_64.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypWitt_e0_linearIndependent
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypWitt.e0_linearIndependent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:20:23.00877+00:00
-- url     : https://prove2.me/theorems/7364de12-42b6-5ee3-8c65-51789272ed2a
-- title:
--   Hyp Witt: e0 linear Independent
-- statement:
--   The Hyp Witt construction uses the e0 linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalWittIsotropicToE0.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalWittIsotropicToE0.lean#L14-L18

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_ed.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicSumNondegenerateFrame
import Definitions.hex_18.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicFreeVectorsSameGram
import Definitions.hex_47.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalWittIsotropicToE0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypWitt

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypWitt.e0_linearIndependent (K : Type) [CommRing K] (M : ℕ) : LinearIndependent K (e0 K M) := by sorry
