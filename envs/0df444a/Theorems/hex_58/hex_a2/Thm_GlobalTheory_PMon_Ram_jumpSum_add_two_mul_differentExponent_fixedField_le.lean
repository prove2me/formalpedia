-- Prove2me | Theorems.hex_58.hex_a2.Thm_GlobalTheory_PMon_Ram_jumpSum_add_two_mul_differentExponent_fixedField_le
-- name    : GlobalTheory.PMon.Ram.jumpSum_add_two_mul_differentExponent_fixedField_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:47:37.30867+00:00
-- url     : https://prove2.me/theorems/58a2188b-48da-5cce-8c83-4a534b7b2548
-- title:
--   Ram: jump Sum add two mul different Exponent fixed Field le
-- statement:
--   The Ram construction uses the jump Sum add two mul different Exponent fixed Field le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumAddTwoMulDifferentExponentLe.lean#L37-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationJumpSumAddTwoMulDifferentExponentLe.lean#L37-L80

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_b7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumAddTwoMulDifferentExponentLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.jumpSum_add_two_mul_differentExponent_fixedField_le (F L : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L]
    [IsGalois F L] (J : Subgroup (L ≃ₐ[F] L)) :
    jumpSum (wild F L) ⊤ J + 2 * differentExponent ↥(IntermediateField.fixedField J) L ≤
      2 * differentExponent F L := by sorry
