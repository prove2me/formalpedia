-- Prove2me | Theorems.hex_4d.hex_59.Thm_V7_Stage5AboveTwoLowerS5F_prefix_sigma_getD
-- name    : V7.Stage5AboveTwoLowerS5F.prefix_sigma_getD
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T17:38:06.860487+00:00
-- url     : https://prove2.me/theorems/4d59afcb-7c50-54f4-8020-529272eea354
-- title:
--   Stage5 Above Two Lower S5 F: prefix sigma get D
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the prefix sigma get D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PrefixState.lean#L114-L131
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PrefixState.lean#L114-L131

import Definitions.hex_d8.hex_70.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_PhysicalLower
import Definitions.hex_18.hex_ea.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixState
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLowerS5A2Envelope

theorem V7.Stage5AboveTwoLowerS5F.prefix_sigma_getD {P : PrefixParameters p d T} {s t : ℕ} (hst : s < t) :
    (prefixState P t).sigmaPrefix.getD s (firstCoordinate P) = sigma P s := by sorry
