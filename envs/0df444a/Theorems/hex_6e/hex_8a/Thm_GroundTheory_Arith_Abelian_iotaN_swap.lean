-- Prove2me | Theorems.hex_6e.hex_8a.Thm_GroundTheory_Arith_Abelian_iotaN_swap
-- name    : GroundTheory.Arith.Abelian.iotaN_swap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:07:54.02577+00:00
-- url     : https://prove2.me/theorems/6e8a3a43-13c7-5c61-ac7c-f77d7b55b77d
-- title:
--   Abelian: iota N swap
-- statement:
--   The Abelian construction uses the iota N swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L28-L41

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsDiscreteValuationRing

theorem GroundTheory.Arith.Abelian.iotaN_swap {n : ℕ} {a b : ℕ∞} (htie : a = b → 2 * a = n) :
    iotaN n b a = -iotaN n a b := by sorry
