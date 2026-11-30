-- Prove2me | Theorems.hex_b8.hex_c0.Thm_GlobalTheory_CompanionTheory_LSeq_alpha_exact
-- name    : GlobalTheory.CompanionTheory.LSeq.alpha_exact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:49:21.341454+00:00
-- url     : https://prove2.me/theorems/b8c0c1e5-df4e-5fcb-9c5d-69b82e5bc16b
-- title:
--   LSeq: alpha exact
-- statement:
--   The LSeq construction uses the alpha exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisLevelSequenceFacts.lean#L45-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisLevelSequenceFacts.lean#L45-L56

import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisLevelSequenceFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LSeq
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)

theorem GlobalTheory.CompanionTheory.LSeq.alpha_exact (n : ℕ) : Function.Exact (alpha A n) (A.red n.le_succ) := by sorry
