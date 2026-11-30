-- Prove2me | Theorems.hex_d1.hex_70.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_card_fst
-- name    : GlobalTheory.CompanionTheory.ConeSecondWeights.card_fst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:29:01.6652+00:00
-- url     : https://prove2.me/theorems/d170e9ab-2bfc-516d-a650-9e2a73c8433c
-- title:
--   Cone Second Weights: card fst
-- statement:
--   The Cone Second Weights construction uses the card fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L115-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L115-L126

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

theorem GlobalTheory.CompanionTheory.ConeSecondWeights.card_fst (B : Finset (Fin n × Fin n)) (a : Fin n) :
    (B.filter fun p => p.1 = a).card = (univ.filter fun b => (a, b) ∈ B).card := by sorry
