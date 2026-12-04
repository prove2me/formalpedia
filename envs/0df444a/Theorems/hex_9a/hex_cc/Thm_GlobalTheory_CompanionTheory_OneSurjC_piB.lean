-- Prove2me | Theorems.hex_9a.hex_cc.Thm_GlobalTheory_CompanionTheory_OneSurjC_piB
-- name    : GlobalTheory.CompanionTheory.OneSurjC.piB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:46:08.408827+00:00
-- url     : https://prove2.me/theorems/9accb854-7e7f-55e8-881f-3d54605c63df
-- title:
--   One Surj C: pi B
-- statement:
--   The One Surj C construction uses the pi B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L295-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L295-L311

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
variable {ι : Type} [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.OneSurjC.piB (A : Sy.{w} R ι) (p s : ℕ) (y : (colK A p).X s) : y ∈ (colK A p).B s ↔ ∀ i, y i ∈ (A.K (ent i)).B s := by sorry
