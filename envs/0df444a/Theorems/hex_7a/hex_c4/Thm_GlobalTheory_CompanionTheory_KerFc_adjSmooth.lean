-- Prove2me | Theorems.hex_7a.hex_c4.Thm_GlobalTheory_CompanionTheory_KerFc_adjSmooth
-- name    : GlobalTheory.CompanionTheory.KerFc.adjSmooth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:01:48.236354+00:00
-- url     : https://prove2.me/theorems/7ac4b8de-cd98-580b-98e1-157efde73bad
-- title:
--   Ker Fc: adj Smooth
-- statement:
--   The Ker Fc construction uses the adj Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelAdjointSmooth.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelAdjointSmooth.lean#L42-L50

import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_f6.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelAdjointSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc

theorem GlobalTheory.CompanionTheory.KerFc.adjSmooth : AdjSmooth := by sorry
