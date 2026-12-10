-- Prove2me | Theorems.hex_ad.hex_2b.Thm_GlobalTheory_UPoinc_dvd_det_sub_one_of_congMod_three_le
-- name    : GlobalTheory.UPoinc.dvd_det_sub_one_of_congMod_three_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T13:39:22.840744+00:00
-- url     : https://prove2.me/theorems/ad2bd120-0e71-5636-8198-0eb44e33cfa0
-- title:
--   UPoinc: dvd det sub one of cong Mod three le
-- statement:
--   The UPoinc construction uses the dvd det sub one of cong Mod three le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdDetSubOneOfCongModThreeLe.lean#L7-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdDetSubOneOfCongModThreeLe.lean#L7-L39

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_08.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdDetSubOneOfCongModThreeLe
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Poinc
open GlobalTheory
open Classical

theorem GlobalTheory.UPoinc.dvd_det_sub_one_of_congMod_three_le (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (L N : ℕ) (hL : 3 ≤ L)
    (γ : X ≃ₗ[ℤ] X) (hγ : ∀ x, CongMod L (γ x) x) : (N : ℤ) ∣ LinearMap.det (γ : X →ₗ[ℤ] X) - 1 := by sorry
