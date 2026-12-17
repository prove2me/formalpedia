-- Prove2me | Theorems.hex_62.hex_d2.Thm_GlobalTheory_BlockPoint_mid_X_left
-- name    : GlobalTheory.BlockPoint.mid_X_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:33:30.97025+00:00
-- url     : https://prove2.me/theorems/62d27674-3f2c-5bb8-b799-6fcc1127fb57
-- title:
--   Block Point: mid X left
-- statement:
--   The Block Point construction uses the mid X left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OddHarmZero.lean#L53-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OddHarmZero.lean#L53-L53

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CovTest
open GlobalTheory GlobalTheory.BlockPoint

theorem GlobalTheory.BlockPoint.mid_X_left {κ : Type} (x y : κ) : mid x y (X x) = C (1 / 2) * (X x + X y) := by sorry
