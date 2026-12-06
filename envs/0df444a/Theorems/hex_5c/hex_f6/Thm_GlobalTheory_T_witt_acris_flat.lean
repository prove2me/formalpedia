-- Prove2me | Theorems.hex_5c.hex_f6.Thm_GlobalTheory_T_witt_acris_flat
-- name    : GlobalTheory.T.witt_acris_flat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:57.228576+00:00
-- url     : https://prove2.me/theorems/5cf61a62-e34a-545e-90c3-3ab7d8f55850
-- title:
--   T: witt acris flat
-- statement:
--   The T construction uses the witt acris flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittAcrisFlatStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittAcrisFlatStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1d.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittAcrisFlat
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_a6.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittAcrisFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.witt_acris_flat : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : CrystallineSemistableComparison.Res l K), Module.Flat (WittVector l r.k) (CrystallineSemistableComparison.Pb.AW r) := by sorry
