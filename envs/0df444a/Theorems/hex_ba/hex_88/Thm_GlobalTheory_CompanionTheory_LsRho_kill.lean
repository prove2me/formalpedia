-- Prove2me | Theorems.hex_ba.hex_88.Thm_GlobalTheory_CompanionTheory_LsRho_kill
-- name    : GlobalTheory.CompanionTheory.LsRho.kill
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:07.909469+00:00
-- url     : https://prove2.me/theorems/ba8888a7-898c-5df6-8742-39f2609b0c7f
-- title:
--   Ls Rho: kill
-- statement:
--   The Ls Rho construction uses the kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHCompEqSmul.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHCompEqSmul.lean#L32-L43

import Mathlib
import Definitions.hex_58.hex_cc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_QuoDMk
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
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
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LsRho
variable {W : Type} [CommRing W]

theorem GlobalTheory.CompanionTheory.LsRho.kill (l : ℕ) (K : Cx.{1} W) (j n : ℕ) (x : (qsys l K j).M n) : ((l : W) ^ n) • x = 0 := by sorry
