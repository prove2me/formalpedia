-- Prove2me | Theorems.hex_86.hex_12.Thm_GlobalTheory_CompanionTheory_LatCHc_subsingleton_Bk_zero
-- name    : GlobalTheory.CompanionTheory.LatCHc.subsingleton_Bk_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:31:28.533111+00:00
-- url     : https://prove2.me/theorems/86127b51-105c-5610-913a-b0e37a4f264b
-- title:
--   Lat CHc: subsingleton Bk zero
-- statement:
--   The Lat CHc construction uses the subsingleton Bk zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FontaineLatticeDpowClosed.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FontaineLatticeDpowClosed.lean#L15-L17

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_85.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfEquiv
import Definitions.hex_ea.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeDpowClosedOfHyp
import Definitions.hex_d8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FontaineLatticeDpowClosed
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCHc

theorem GlobalTheory.CompanionTheory.LatCHc.subsingleton_Bk_zero (l : ℕ) [Fact l.Prime] : Subsingleton (Lat.Bk l 0) := by sorry
