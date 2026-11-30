-- Prove2me | Theorems.hex_6c.hex_eb.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_rhoV_gap
-- name    : GlobalTheory.CompanionTheory.ConeSecondWeights.rhoV_gap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:29:12.965126+00:00
-- url     : https://prove2.me/theorems/6cebebf6-31a9-5243-8518-7b5ee83f7ee7
-- title:
--   Cone Second Weights: rho V gap
-- statement:
--   The Cone Second Weights construction uses the rho V gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L203-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L203-L206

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

theorem GlobalTheory.CompanionTheory.ConeSecondWeights.rhoV_gap {a b : Fin n} (h : a < b) : 0 < rhoV n a - rhoV n b := by sorry
