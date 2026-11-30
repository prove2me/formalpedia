-- Prove2me | Theorems.hex_b1.hex_16.Thm_GlobalTheory_Hk_UDia_cast_toNat_emod
-- name    : GlobalTheory.Hk.UDia.cast_toNat_emod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:08:46.994011+00:00
-- url     : https://prove2.me/theorems/b116e09b-d1ab-4178-9884-83900c8df733
-- title:
--   UDia: cast to Nat emod
-- statement:
--   The UDia construction uses the cast to Nat emod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeUOperatorExplicitCommDiamondOperatorOfMatrix.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeUOperatorExplicitCommDiamondOperatorOfMatrix.lean#L104-L108

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_c1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitCommDiamondOperatorOfMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.UDia

theorem GlobalTheory.Hk.UDia.cast_toNat_emod {q : ℕ} (hq : 0 < q) (x : ℤ) :
    (((x % (q : ℤ)).toNat : ℕ) : ZMod q) = (x : ZMod q) := by sorry
