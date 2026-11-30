-- Prove2me | Theorems.hex_92.hex_70.Thm_GlobalTheory_CompanionTheory_KerFc_norm_phaseRoot
-- name    : GlobalTheory.CompanionTheory.KerFc.norm_phaseRoot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:25:59.137898+00:00
-- url     : https://prove2.me/theorems/9270fbcb-a388-49a8-8ce6-05feab2c9ecc
-- title:
--   Ker Fc: norm phase Root
-- statement:
--   The Ker Fc construction uses the norm phase Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RapidFactorization.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RapidFactorization.lean#L13-L16

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_bb.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RapidFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc

theorem GlobalTheory.CompanionTheory.KerFc.norm_phaseRoot (z : ℂ) : ‖phaseRoot z‖ = Real.sqrt ‖z‖ := by sorry
