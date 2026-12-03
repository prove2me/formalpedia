-- Prove2me | Theorems.hex_a9.hex_92.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Top_WallBound_l1_le_card_mul_of_norm_le_one__0828c0ba5f97
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Top_WallBound_l1_le_card_mul_of_norm_le_one__0828c0ba5f97
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:33:21.382414+00:00
-- url     : https://prove2.me/theorems/a992e1d4-2102-5775-8975-a75c0fe46c0e
-- title:
--   P2 M Global Theory Companion Theory Ar Top Wall Bound l1 le card mul of norm le one  0828c0ba5f97: P2 M Global Theory Companion Theory Ar Top Wall Bound l1 le card mul of norm le one  0828c0ba5f97
-- statement:
--   The P2 M Global Theory Companion Theory Ar Top Wall Bound l1 le card mul of norm le one  0828c0ba5f97 construction uses the P2 M Global Theory Companion Theory Ar Top Wall Bound l1 le card mul of norm le one  0828c0ba5f97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/TowerWeilTheorem.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/TowerWeilTheorem.lean#L25-L34

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ab.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithFunctionalLipschitzWeightsStatement
import Definitions.hex_6e.hex_89.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerComponentHeightBoundStatement
import Definitions.hex_c3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerGapHeightUniformBoundStatement
import Definitions.hex_a6.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PerturbedWeightGapBoundsStatement
import Definitions.hex_85.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeLeGapStatement
import Definitions.hex_3b.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ContinuousWallBoundExtendStatement
import Definitions.hex_29.hex_43.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerWeilTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory.CompanionTheory.Ar.Top.WallBound
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_Top_WallBound_l1_le_card_mul_of_norm_le_one__0828c0ba5f97 (lam : Wt Ψ N) (h : ‖lam‖ ≤ 1) : l1 lam ≤ (Fintype.card Ψ : ℝ) * N := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Top».«WallBound».«l1_le_card_mul_of_norm_le_one'» := P2M_GlobalTheory_CompanionTheory_Ar_Top_WallBound_l1_le_card_mul_of_norm_le_one__0828c0ba5f97
