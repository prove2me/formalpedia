-- Prove2me | Theorems.hex_95.hex_14.Thm_GlobalTheory_HoweR_coinv_top_or_rat
-- name    : GlobalTheory.HoweR.coinv_top_or_rat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:54:33.050642+00:00
-- url     : https://prove2.me/theorems/95148bd5-6ec7-5f06-b076-dcdbfff080a1
-- title:
--   Howe R: coinv top or rat
-- statement:
--   The Howe R construction uses the coinv top or rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoinvTopOrRat.lean#L7-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoinvTopOrRat.lean#L7-L58

import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_36.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoinvTopOrRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR

theorem GlobalTheory.HoweR.coinv_top_or_rat (P Q R S : ℕ) (x : ℂ) :
    coinv P Q R S x = ⊤ ∨ ∃ x' : ℚ, coinv P Q R S x = coinv P Q R S (x' : ℂ) := by sorry
