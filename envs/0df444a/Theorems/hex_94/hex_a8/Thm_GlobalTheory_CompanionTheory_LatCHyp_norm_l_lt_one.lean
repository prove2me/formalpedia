-- Prove2me | Theorems.hex_94.hex_a8.Thm_GlobalTheory_CompanionTheory_LatCHyp_norm_l_lt_one
-- name    : GlobalTheory.CompanionTheory.LatCHyp.norm_l_lt_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:21:23.12011+00:00
-- url     : https://prove2.me/theorems/94a8f468-0eeb-5691-a5e9-5cb5ad132bd6
-- title:
--   Lat CHyp: norm l lt one
-- statement:
--   The Lat CHyp construction uses the norm l lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfEquiv.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfEquiv.lean#L45-L46

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_85.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfEquiv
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
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCHyp
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.LatCHyp.norm_l_lt_one : ‖((l : OC l) : ℂ_[l])‖ < 1 := by sorry
