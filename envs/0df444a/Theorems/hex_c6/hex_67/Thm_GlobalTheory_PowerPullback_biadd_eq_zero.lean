-- Prove2me | Theorems.hex_c6.hex_67.Thm_GlobalTheory_PowerPullback_biadd_eq_zero
-- name    : GlobalTheory.PowerPullback.biadd_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:28:07.046205+00:00
-- url     : https://prove2.me/theorems/c667f6f7-0401-5f15-be82-c92885cc7a43
-- title:
--   Power Pullback: biadd eq zero
-- statement:
--   The Power Pullback construction uses the biadd eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SiegelPullbackIffEighthPowerPullback.lean#L20-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SiegelPullbackIffEighthPowerPullback.lean#L20-L59

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_d0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIffEighthPowerPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.PowerPullback

theorem GlobalTheory.PowerPullback.biadd_eq_zero {G M : Type*} [CommGroup G] [AddCommGroup M] (D : G → G → M)
    (hB : ∀ x x' y, D (x * x') y = D x y + D x' y) (hs : ∀ x y, D x y = D y x) {n : ℕ}
    (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hW : (W + W.transpose).det = 1)
    (h : ∀ x : Fin (n + 1) → G, ∑ uv : Fin (n + 1) × Fin (n + 1), W uv.1 uv.2 • D (x uv.1) (x uv.2) = 0)
    (a b : G) : D a b = 0 := by sorry
