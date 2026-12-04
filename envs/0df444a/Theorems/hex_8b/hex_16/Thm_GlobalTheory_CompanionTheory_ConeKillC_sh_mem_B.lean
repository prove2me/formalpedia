-- Prove2me | Theorems.hex_8b.hex_16.Thm_GlobalTheory_CompanionTheory_ConeKillC_sh_mem_B
-- name    : GlobalTheory.CompanionTheory.ConeKillC.sh_mem_B
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:20:21.103204+00:00
-- url     : https://prove2.me/theorems/8b164803-7c3a-56d7-8c4e-ea97cfe4786b
-- title:
--   Cone Kill C: sh mem B
-- statement:
--   The Cone Kill C construction uses the sh mem B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBOfSub.lean#L314-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBOfSub.lean#L314-L324

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeKillC
universe w
variable {R : Type} [CommRing R]
variable {A A' : Cx.{w} R}

theorem GlobalTheory.CompanionTheory.ConeKillC.sh_mem_B {n : ℕ} (x : A.X n) (h : x ∈ A.B n) : (show (sh A).X (n + 1) from x) ∈ (sh A).B (n + 1) := by sorry
