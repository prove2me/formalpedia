-- Prove2me | Theorems.hex_d8.hex_5e.Thm_GlobalTheory_KZ_UnRoot_val_eq_one_iff
-- name    : GlobalTheory.KZ.UnRoot.val_eq_one_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:32:42.082487+00:00
-- url     : https://prove2.me/theorems/d85e631b-923d-5f56-bab2-d95a471cafd8
-- title:
--   Un Root: val eq one iff
-- statement:
--   The Un Root construction uses the val eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemModularUnitsOfRootMemKummerAdjoin.lean#L39-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemModularUnitsOfRootMemKummerAdjoin.lean#L39-L49

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_4f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitMulPowOfKummerVanishesOnInertiaCurve
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_6b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfPowEqOne
import Definitions.hex_46.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularUnitsOfRootMemKummerAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Polynomial
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.UnRoot

theorem GlobalTheory.KZ.UnRoot.val_eq_one_iff {F : Type} [Field F] (T : ValuationSubring F) (y : F) :
    T.valuation y = 1 ↔ y ≠ 0 ∧ y ∈ T ∧ y⁻¹ ∈ T := by sorry
