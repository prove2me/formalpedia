-- Prove2me | Theorems.hex_85.hex_b8.Thm_GlobalTheory_SandwichRigid_cancel_smul
-- name    : GlobalTheory.SandwichRigid.cancel_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:57:44.018124+00:00
-- url     : https://prove2.me/theorems/85b8cbfb-16bb-555b-ac6d-0ff14ca300d4
-- title:
--   Sandwich Rigid: cancel smul
-- statement:
--   The Sandwich Rigid construction uses the cancel smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DatumMorphismMatrixCompat.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DatumMorphismMatrixCompat.lean#L18-L23

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_3b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuCoeffZeroNeZero
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_c1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdOfDvdIterates
import Definitions.hex_8c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumMorphismMatrixCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat Matrix TensorProduct
open GlobalTheory GlobalTheory.SandwichRigid
variable {A : Type} [CommRing A] [IsDomain A]

theorem GlobalTheory.SandwichRigid.cancel_smul {m n : ℕ} {a : A} (ha : a ≠ 0) {X Y : Matrix (Fin m) (Fin n) A}
    (hXY : a • X = a • Y) : X = Y := by sorry
