-- Prove2me | Theorems.hex_af.hex_42.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_cmul_zero_right
-- name    : GlobalTheory.KummerEisensteinGalois.UpSplit.cmul_zero_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:54:46.348652+00:00
-- url     : https://prove2.me/theorems/af4232f1-06af-5737-bafc-5eb4e3948733
-- title:
--   Up Split: cmul zero right
-- statement:
--   The Up Split construction uses the cmul zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L62-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L62-L71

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

theorem GlobalTheory.KummerEisensteinGalois.UpSplit.cmul_zero_right (p : ℕ) (f B : ℕ → K) (hB : ∀ i, p ∣ i → B i = 0) (r : ℕ) :
    cmul (vp p f) B (p * r) = 0 := by sorry
