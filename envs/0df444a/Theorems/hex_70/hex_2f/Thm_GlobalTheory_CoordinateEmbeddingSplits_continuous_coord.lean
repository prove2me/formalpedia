-- Prove2me | Theorems.hex_70.hex_2f.Thm_GlobalTheory_CoordinateEmbeddingSplits_continuous_coord
-- name    : GlobalTheory.CoordinateEmbeddingSplits.continuous_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:56:29.672156+00:00
-- url     : https://prove2.me/theorems/702f8f0a-55f6-53ec-be24-e22c462e9f86
-- title:
--   Coordinate Embedding Splits: continuous coord
-- statement:
--   The Coordinate Embedding Splits construction uses the continuous coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousOfMem.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousOfMem.lean#L63-L67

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

theorem GlobalTheory.CoordinateEmbeddingSplits.continuous_coord (τ : E →+* ℂ) : Continuous (coord τ) := by sorry
