-- Prove2me | Theorems.hex_c3.hex_13.Thm_GlobalTheory_HeightBound_height_le_of_isCompact
-- name    : GlobalTheory.HeightBound.height_le_of_isCompact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:18:55.788435+00:00
-- url     : https://prove2.me/theorems/c3132836-4328-5dfe-9d6c-06ef095063ab
-- title:
--   Height Bound: height le of is Compact
-- statement:
--   The Height Bound construction uses the height le of is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLeOfIsCompact.lean#L10-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLeOfIsCompact.lean#L10-L40

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_de.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeOfIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.HeightBound

theorem GlobalTheory.HeightBound.height_le_of_isCompact : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Q : Set (Lie E a)),
    IsCompact Q → Q ⊆ invSet E a →
    ∃ H : ℝ, ∀ y : GL (Fin a) (Cinf E), toL y.val ∈ Q → GlobalTheory.CuspRep.height y ≤ H := by sorry
