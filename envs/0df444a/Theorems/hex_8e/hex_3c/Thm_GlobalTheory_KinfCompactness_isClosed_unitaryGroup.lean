-- Prove2me | Theorems.hex_8e.hex_3c.Thm_GlobalTheory_KinfCompactness_isClosed_unitaryGroup
-- name    : GlobalTheory.KinfCompactness.isClosed_unitaryGroup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:19:33.320137+00:00
-- url     : https://prove2.me/theorems/8e3c9d51-d86f-5a40-967d-c00a09b8eb0f
-- title:
--   Kinf Compactness: is Closed unitary Group
-- statement:
--   The Kinf Compactness construction uses the is Closed unitary Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompactSpaceMaximalCompactUnitaryInfinite.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompactSpaceMaximalCompactUnitaryInfinite.lean#L17-L23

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

theorem GlobalTheory.KinfCompactness.isClosed_unitaryGroup (E : Type) [Field E] (a : ℕ) :
    IsClosed (Matrix.unitaryGroup (Fin a) (Cinf E) : Set (Matrix (Fin a) (Fin a) (Cinf E))) := by sorry
