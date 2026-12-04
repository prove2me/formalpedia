-- Prove2me | Theorems.hex_54.hex_7d.Thm_GlobalTheory_TorsionCover_exists_free_of_killed
-- name    : GlobalTheory.TorsionCover.exists_free_of_killed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:41:50.454501+00:00
-- url     : https://prove2.me/theorems/547d86d5-88ce-58e4-a1b5-a65169608ff4
-- title:
--   Torsion Cover: exists free of killed
-- statement:
--   The Torsion Cover construction uses the exists free of killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsFiniteEtaleCoverConstantTorsion.lean#L22-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsFiniteEtaleCoverConstantTorsion.lean#L22-L91

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_bb.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteEtaleCoverConstantTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.TorsionCover

theorem GlobalTheory.TorsionCover.exists_free_of_killed {H : Type} [CommGroup H] {n r : ℕ} (hn : n ≠ 0) (hk : ∀ x : H, x ^ n = 1)
    (hc : ∀ d, d ∣ n → Nat.card {x : H // x ^ d = 1} = d ^ r) :
    ∀ s, s ≤ r → ∃ v : Fin s → H, ∀ c : Fin s → ℤ, ∏ i, v i ^ c i = 1 → ∀ i, (n : ℤ) ∣ c i := by sorry
