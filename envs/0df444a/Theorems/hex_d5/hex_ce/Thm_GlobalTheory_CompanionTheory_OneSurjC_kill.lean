-- Prove2me | Theorems.hex_d5.hex_ce.Thm_GlobalTheory_CompanionTheory_OneSurjC_kill
-- name    : GlobalTheory.CompanionTheory.OneSurjC.kill
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:46:46.493895+00:00
-- url     : https://prove2.me/theorems/d5ceaec8-0f3c-55d8-964d-fad2aa6193f1
-- title:
--   One Surj C: kill
-- statement:
--   The One Surj C construction uses the kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L58-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L58-L76

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R}

theorem GlobalTheory.CompanionTheory.OneSurjC.kill (p a : ℕ) (z : K.X p a) (hz : z ∈ (K.col p).B a) :
    ∃ g, Pv K (p + a) g ∧ Vn K a g ∧ Vn K a (K.D g - K.sgl p a z) := by sorry
