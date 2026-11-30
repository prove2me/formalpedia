-- Prove2me | Theorems.hex_b2.hex_ee.Thm_GlobalTheory_LevelIndexCompare_aux_iff_lattice_length_bound_and_kernel_clause
-- name    : GlobalTheory.LevelIndexCompare.aux_iff_lattice_length_bound_and_kernel_clause
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:46:08.592265+00:00
-- url     : https://prove2.me/theorems/b2ee0241-925b-476a-99ed-72d3b1d93d7b
-- title:
--   Level Index Compare: aux iff lattice length bound and kernel clause
-- statement:
--   The Level Index Compare construction uses the aux iff lattice length bound and kernel clause property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IndexAtLevelIffOuterClausesAnd.lean#L309-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IndexAtLevelIffOuterClausesAnd.lean#L309-L311

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelIndexCompare
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.IndexAtLevelRanks
variable (D : D7) (u : D.what₂.Word)

theorem GlobalTheory.LevelIndexCompare.aux_iff_lattice_length_bound_and_kernel_clause (C : ℝ) : product_first_zeroth_parts.Conclusion5 D u C ↔ OuterClauses D u ∧ MiddleClause D u C := by sorry
