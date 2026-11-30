-- Prove2me | Theorems.hex_99.hex_a3.Thm_GlobalTheory_KinfCompactness_norm_entry_le_one
-- name    : GlobalTheory.KinfCompactness.norm_entry_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:56:36.927627+00:00
-- url     : https://prove2.me/theorems/99a357f9-0b62-50ae-b103-5992a18a4512
-- title:
--   Kinf Compactness: norm entry le one
-- statement:
--   The Kinf Compactness construction uses the norm entry le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompactSpaceMaximalCompactUnitaryInfinite.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompactSpaceMaximalCompactUnitaryInfinite.lean#L7-L15

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_6b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompactSpaceMaximalCompactUnitaryInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.KinfCompactness

theorem GlobalTheory.KinfCompactness.norm_entry_le_one {E : Type} [Field E] {a : ℕ} {M : Matrix (Fin a) (Fin a) (Cinf E)}
    (hM : star M * M = 1) (i j : Fin a) (w : NumberField.InfinitePlace E) : ‖M i j w‖ ≤ 1 := by sorry
