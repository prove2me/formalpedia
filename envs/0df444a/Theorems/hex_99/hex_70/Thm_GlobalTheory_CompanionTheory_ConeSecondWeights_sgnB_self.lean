-- Prove2me | Theorems.hex_99.hex_70.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_sgnB_self
-- name    : GlobalTheory.CompanionTheory.ConeSecondWeights.sgnB_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:38:23.005031+00:00
-- url     : https://prove2.me/theorems/99705c3c-b2e7-4905-a280-ff026cb348e5
-- title:
--   Cone Second Weights: sgn B self
-- statement:
--   The Cone Second Weights construction uses the sgn B self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L98-L99

import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeNoSecondWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeSecondWeights
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ConeSecondWeights.sgnB_self (B : Finset (Fin n × Fin n)) (a : Fin n) : sgnB B a a = 0 := by sorry
