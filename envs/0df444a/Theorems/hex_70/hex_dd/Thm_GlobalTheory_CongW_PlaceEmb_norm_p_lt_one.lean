-- Prove2me | Theorems.hex_70.hex_dd.Thm_GlobalTheory_CongW_PlaceEmb_norm_p_lt_one
-- name    : GlobalTheory.CongW.PlaceEmb.norm_p_lt_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:03:02.697744+00:00
-- url     : https://prove2.me/theorems/70ddd580-a432-5228-aacf-85a715adb397
-- title:
--   Place Emb: norm p lt one
-- statement:
--   The Place Emb construction uses the norm p lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeOneOfIsIntegralInt.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormLeOneOfIsIntegralInt.lean#L63-L67

import Mathlib
import Definitions.hex_1d.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongWtLvLac
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeOneOfIsIntegralInt
import Theorems.hex_39.hex_35.Thm_GlobalTheory_ResidueRoot_norm_p_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CongW GlobalTheory.CongW.PlaceEmb
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.CongW.PlaceEmb.norm_p_lt_one : ‖(p : PadicAlgCl p)‖ < 1 := by sorry
