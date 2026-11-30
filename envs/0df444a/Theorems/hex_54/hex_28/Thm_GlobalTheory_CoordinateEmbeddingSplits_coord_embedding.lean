-- Prove2me | Theorems.hex_54.hex_28.Thm_GlobalTheory_CoordinateEmbeddingSplits_coord_embedding
-- name    : GlobalTheory.CoordinateEmbeddingSplits.coord_embedding
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:35:48.204389+00:00
-- url     : https://prove2.me/theorems/5428bb80-506a-54e2-a580-9ad6c206e3eb
-- title:
--   Coordinate Embedding Splits: coord embedding
-- statement:
--   The Coordinate Embedding Splits construction uses the coord embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousOfMem.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousOfMem.lean#L70-L73

import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_10.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CoordinateEmbeddingSplits
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
omit [NumberField E] [IsCMField E]

theorem GlobalTheory.CoordinateEmbeddingSplits.coord_embedding (w : InfinitePlace E) (a : Cinf E) : coord w.embedding a = a w := by sorry
