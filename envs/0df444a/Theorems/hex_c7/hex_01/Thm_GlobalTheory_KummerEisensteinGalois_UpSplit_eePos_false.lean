-- Prove2me | Theorems.hex_c7.hex_01.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_eePos_false
-- name    : GlobalTheory.KummerEisensteinGalois.UpSplit.eePos_false
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:53:03.395579+00:00
-- url     : https://prove2.me/theorems/c70183f0-23ed-4759-9346-1f7f6ac5596b
-- title:
--   Up Split: ee Pos false
-- statement:
--   The Up Split construction uses the ee Pos false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L154-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L154-L156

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

theorem GlobalTheory.KummerEisensteinGalois.UpSplit.eePos_false (N p m : ℕ) (ψ : DirichletCharacter K (p ^ m)) (t : ℤ) (ζ : K) (n : ℕ) :
    eePos N p m ψ t ζ false n = ∑ d ∈ n.divisors, if ¬ p ∣ n / d ∧ ¬ p ∣ d then eeTerm p m ψ t ζ d else 0 := by sorry
