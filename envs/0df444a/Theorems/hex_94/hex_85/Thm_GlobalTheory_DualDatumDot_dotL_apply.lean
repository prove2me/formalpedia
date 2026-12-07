-- Prove2me | Theorems.hex_94.hex_85.Thm_GlobalTheory_DualDatumDot_dotL_apply
-- name    : GlobalTheory.DualDatumDot.dotL_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:17.63909+00:00
-- url     : https://prove2.me/theorems/94850759-8dc0-5e95-a60e-9e8c9bc0005b
-- title:
--   Dual Datum Dot: dot L apply
-- statement:
--   The Dual Datum Dot construction uses the dot L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToLinTransposeDot.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToLinTransposeDot.lean#L24-L24

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_d1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularOfMulEqSmul
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_c0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupOmegaFiniteFreeAndPSqMemDlogSpan
import Definitions.hex_15.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichStarRep
import Definitions.hex_07.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIntegers
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_40.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToLinTransposeDot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DualDatumDot

theorem GlobalTheory.DualDatumDot.dotL_apply {O : Type} [CommRing O] {h : ℕ} (u m : Fin h → O) : dotL u m = u ⬝ᵥ m := by sorry
