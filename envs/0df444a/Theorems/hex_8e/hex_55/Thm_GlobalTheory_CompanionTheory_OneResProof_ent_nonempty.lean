-- Prove2me | Theorems.hex_8e.hex_55.Thm_GlobalTheory_CompanionTheory_OneResProof_ent_nonempty
-- name    : GlobalTheory.CompanionTheory.OneResProof.ent_nonempty
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:00:08.704864+00:00
-- url     : https://prove2.me/theorems/8e552c99-66f4-5ce4-a13c-e88a910bc43c
-- title:
--   One Res Proof: ent nonempty
-- statement:
--   The One Res Proof construction uses the ent nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneResOfOneLow.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneResOfOneLow.lean#L98-L99

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_2c.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneResOfOneLow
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
set_option linter.unusedVariables false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
universe w
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneResProof
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.OneResProof.ent_nonempty {n : ℕ} (i : Fin (n + 1) → ι) : (ent i).Nonempty := by sorry
