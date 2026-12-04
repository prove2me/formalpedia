-- Prove2me | Theorems.hex_83.hex_4b.Thm_GlobalTheory_CompanionTheory_BruhatCell_span_range_lowerLeft
-- name    : GlobalTheory.CompanionTheory.BruhatCell.span_range_lowerLeft
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:32:26.71912+00:00
-- url     : https://prove2.me/theorems/834b9834-0980-5535-a24b-6a4ee41f949f
-- title:
--   Bruhat Cell: span range lower Left
-- statement:
--   The Bruhat Cell construction uses the span range lower Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpanRangeComplementTransform.lean#L54-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpanRangeComplementTransform.lean#L54-L63

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_9d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlockMatrixTwoByTwoFinEq
import Definitions.hex_6d.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanRangeComplementTransform
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BruhatCell
variable {K : Type} [Field K]

theorem GlobalTheory.CompanionTheory.BruhatCell.span_range_lowerLeft : ∀ {K : Type} [Field K] {n r : ℕ}, r ≤ n →
    ∀ (c : Matrix (Fin r) (Fin n) K) (a p : Matrix (Fin n) (Fin n) K), IsCompl c a → IsUnit p.det →
      Submodule.span K (Set.range (p * -(eId K n r * a))) = Submodule.span K (Set.range c) := by sorry
