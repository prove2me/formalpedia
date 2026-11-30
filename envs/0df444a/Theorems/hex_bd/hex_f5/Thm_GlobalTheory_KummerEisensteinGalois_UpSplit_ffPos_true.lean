-- Prove2me | Theorems.hex_bd.hex_f5.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_ffPos_true
-- name    : GlobalTheory.KummerEisensteinGalois.UpSplit.ffPos_true
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:43.474828+00:00
-- url     : https://prove2.me/theorems/bdf5536d-ea45-499c-89b8-6e3139da903f
-- title:
--   Up Split: ff Pos true
-- statement:
--   The Up Split construction uses the ff Pos true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L77-L79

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

theorem GlobalTheory.KummerEisensteinGalois.UpSplit.ffPos_true (N p m k : ℕ) (ψ : DirichletCharacter K (p ^ m)) (x t : ℤ) (ζ : K) (n : ℕ) :
    ffPos N p m k ψ x t ζ true n = ∑ d ∈ n.divisors, if ¬ p ∣ n / d then ffTerm N p m k ψ x t ζ n d else 0 := by sorry
