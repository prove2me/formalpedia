-- Prove2me | Theorems.hex_4b.hex_53.Thm_P2M_GlobalTheory_VolBoxMajorant_tsum_pi_prod_ennreal__192cf47d4d03
-- name    : P2M_GlobalTheory_VolBoxMajorant_tsum_pi_prod_ennreal__192cf47d4d03
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:39:55.706222+00:00
-- url     : https://prove2.me/theorems/4b53512d-3ac5-4fd3-9065-8bedf6d87d5a
-- title:
--   P2 M Global Theory Vol Box Majorant tsum pi prod ennreal  192cf47d4d03: P2 M Global Theory Vol Box Majorant tsum pi prod ennreal  192cf47d4d03
-- statement:
--   The P2 M Global Theory Vol Box Majorant tsum pi prod ennreal  192cf47d4d03 construction uses the P2 M Global Theory Vol Box Majorant tsum pi prod ennreal  192cf47d4d03 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TsumExpNegAbsIntLtTop.lean#L7-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TsumExpNegAbsIntLtTop.lean#L7-L35

import Mathlib
import Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumExpNegAbsIntLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.VolBoxMajorant

theorem P2M_GlobalTheory_VolBoxMajorant_tsum_pi_prod_ennreal__192cf47d4d03 : ∀ {ι : Type} [Fintype ι] {X : ι → Type} (φ : ∀ i, X i → ℝ≥0∞),
    ∑' x : ∀ i, X i, ∏ i, φ i (x i) = ∏ i, ∑' y, φ i y := by sorry

alias «GlobalTheory».«VolBoxMajorant».«tsum_pi_prod_ennreal'» := P2M_GlobalTheory_VolBoxMajorant_tsum_pi_prod_ennreal__192cf47d4d03
