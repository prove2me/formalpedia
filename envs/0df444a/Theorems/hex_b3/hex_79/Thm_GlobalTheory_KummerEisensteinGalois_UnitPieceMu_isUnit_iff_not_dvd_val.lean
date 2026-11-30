-- Prove2me | Theorems.hex_b3.hex_79.Thm_GlobalTheory_KummerEisensteinGalois_UnitPieceMu_isUnit_iff_not_dvd_val
-- name    : GlobalTheory.KummerEisensteinGalois.UnitPieceMu.isUnit_iff_not_dvd_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:07:34.153827+00:00
-- url     : https://prove2.me/theorems/b3793015-1c71-458f-bb3c-5e778322e8a8
-- title:
--   Unit Piece Mu: is Unit iff not dvd val
-- statement:
--   The Unit Piece Mu construction uses the is Unit iff not dvd val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveCharacterEntrySumEisensteinProduct.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveCharacterEntrySumEisensteinProduct.lean#L10-L14

import Mathlib
import Definitions.hex_cf.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DropConst
import Definitions.hex_8e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveCharacterEntrySumEisensteinProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPiece Finset
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPieceMu
variable {K : Type} [Field K] [CharZero K]

theorem GlobalTheory.KummerEisensteinGalois.UnitPieceMu.isUnit_iff_not_dvd_val (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (c : ZMod (p ^ m)) :
    IsUnit c ↔ ¬ p ∣ c.val := by sorry
