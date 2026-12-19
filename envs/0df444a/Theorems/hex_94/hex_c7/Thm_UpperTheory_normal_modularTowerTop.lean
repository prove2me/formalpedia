-- Prove2me | Theorems.hex_94.hex_c7.Thm_UpperTheory_normal_modularTowerTop
-- name    : UpperTheory.normal_modularTowerTop
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T18:11:05.009485+00:00
-- url     : https://prove2.me/theorems/94c7f344-59bc-58a8-ba8e-2c91fe4762a5
-- title:
--   Upper Theory: normal modular Tower Top
-- statement:
--   The Upper Theory construction uses the normal modular Tower Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/NormalModularTowerTop.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/NormalModularTowerTop.lean#L9-L12

import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KmapSubMemOfASet
import Definitions.hex_b1.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_NormalModularTowerTopAlgebraModel
import Definitions.hex_c8.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_NormalModularTowerTop
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 Polynomial
attribute [local instance] algMdl algPoly algRat
attribute [-instance] UpperTheory.V.Alg.IsCO.toIsLocalRing

theorem UpperTheory.normal_modularTowerTop :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) {M : ℕ}, M ≠ 0 → Normal (topF X M) (topL X M) := by sorry
