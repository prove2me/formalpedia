-- Prove2me | Theorems.hex_7d.hex_eb.Thm_GlobalTheory_CompanionTheory_GrPiece_subsingleton_tmul
-- name    : GlobalTheory.CompanionTheory.GrPiece.subsingleton_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:07:49.249124+00:00
-- url     : https://prove2.me/theorems/7deb6169-0826-575d-9555-f66b7a32c03c
-- title:
--   Gr Piece: subsingleton tmul
-- statement:
--   The Gr Piece construction uses the subsingleton tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedSplitRangeIsoOfInterval.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedSplitRangeIsoOfInterval.lean#L10-L15

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_49.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingTensorFiltrationStatement
import Definitions.hex_8f.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplitRangeIsoOfInterval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrPiece

theorem GlobalTheory.CompanionTheory.GrPiece.subsingleton_tmul {O N M : Type} [CommRing O] [AddCommGroup N] [Module O N] [AddCommGroup M] [Module O M]
    [Subsingleton M] (y : N ⊗[O] M) : y = 0 := by sorry
