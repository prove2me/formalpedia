-- Prove2me | Theorems.hex_49.hex_b6.Thm_P2M_GlobalTheory_DualDatumDot_toLin__transpose_dot_4bbdb8b34d4b
-- name    : P2M_GlobalTheory_DualDatumDot_toLin__transpose_dot_4bbdb8b34d4b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:27.284011+00:00
-- url     : https://prove2.me/theorems/49b66f7a-4bee-5571-a819-a8d3b463900e
-- title:
--   P2 M Global Theory Dual Datum Dot to Lin  transpose dot 4bbdb8b34d4b: P2 M Global Theory Dual Datum Dot to Lin  transpose dot 4bbdb8b34d4b
-- statement:
--   The P2 M Global Theory Dual Datum Dot to Lin  transpose dot 4bbdb8b34d4b construction uses the P2 M Global Theory Dual Datum Dot to Lin  transpose dot 4bbdb8b34d4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToLinTransposeDot.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToLinTransposeDot.lean#L34-L38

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
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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

theorem P2M_GlobalTheory_DualDatumDot_toLin__transpose_dot_4bbdb8b34d4b {A O : Type} [CommRing A] [CommRing O] (θ : A →+* O) {h : ℕ}
    (X : Matrix (Fin h) (Fin h) A) (a b : Fin h → O) :
    Matrix.toLin' (Xᵀ.map θ) a ⬝ᵥ b = a ⬝ᵥ Matrix.toLin' (X.map θ) b := by sorry

alias «GlobalTheory».«DualDatumDot».«toLin'_transpose_dot» := P2M_GlobalTheory_DualDatumDot_toLin__transpose_dot_4bbdb8b34d4b
