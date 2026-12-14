-- Prove2me | Theorems.hex_ac.hex_90.Thm_P2M_GlobalTheory_MellinEntire_le_inv_of_le_one__b1143e9a535b
-- name    : P2M_GlobalTheory_MellinEntire_le_inv_of_le_one__b1143e9a535b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:07:37.108317+00:00
-- url     : https://prove2.me/theorems/ac903d77-7a42-5de5-9cfd-ea7aaddf0f00
-- title:
--   P2 M Global Theory Mellin Entire le inv of le one  b1143e9a535b: P2 M Global Theory Mellin Entire le inv of le one  b1143e9a535b
-- statement:
--   The P2 M Global Theory Mellin Entire le inv of le one  b1143e9a535b construction uses the P2 M Global Theory Mellin Entire le inv of le one  b1143e9a535b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MellinTypeIntegralEntireOfRapidDecay.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MellinTypeIntegralEntireOfRapidDecay.lean#L17-L18

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContraIff
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_53.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MellinTypeIntegralEntireOfRapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.MellinEntire

theorem P2M_GlobalTheory_MellinEntire_le_inv_of_le_one__b1143e9a535b {t : ℝ} (ht : 0 < t) (h : t ≤ 1) : t ≤ t⁻¹ := by sorry

alias «GlobalTheory».«MellinEntire».«le_inv_of_le_one'» := P2M_GlobalTheory_MellinEntire_le_inv_of_le_one__b1143e9a535b
