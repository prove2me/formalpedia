-- Prove2me | Theorems.hex_a8.hex_31.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_cmul_zero_left
-- name    : GlobalTheory.KummerEisensteinGalois.UpSplit.cmul_zero_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:55:06.860214+00:00
-- url     : https://prove2.me/theorems/a831386a-a13f-4468-ae2a-765ec221f146
-- title:
--   Up Split: cmul zero left
-- statement:
--   The Up Split construction uses the cmul zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L47-L60

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EePosFalseDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UpSplit
open GlobalTheory.KummerEisensteinGalois
variable {K : Type*} [Field K] [CharZero K]

theorem GlobalTheory.KummerEisensteinGalois.UpSplit.cmul_zero_left (p : ℕ) (A g : ℕ → K) (hA : ∀ i, p ∣ i → A i = 0) (r : ℕ) :
    cmul A (vp p g) (p * r) = 0 := by sorry
