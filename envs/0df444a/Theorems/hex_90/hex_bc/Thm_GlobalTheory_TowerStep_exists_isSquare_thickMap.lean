-- Prove2me | Theorems.hex_90.hex_bc.Thm_GlobalTheory_TowerStep_exists_isSquare_thickMap
-- name    : GlobalTheory.TowerStep.exists_isSquare_thickMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:55:34.852959+00:00
-- url     : https://prove2.me/theorems/90bc32b2-1819-5e2e-8406-8115039c262e
-- title:
--   Tower Step: exists is Square thick Map
-- statement:
--   The Tower Step construction uses the exists is Square thick Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleThickeningSquareTheorem.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleThickeningSquareTheorem.lean#L30-L33

import Mathlib
import Definitions.hex_8a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AxisTrivialLineBundleGroupPullbackStatement
import Definitions.hex_e4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackId
import Definitions.hex_3f.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleLiftSquareZeroOfMumfordBundleStatement
import Definitions.hex_31.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoMumfordLambdaOfLocalQuotientStatement
import Definitions.hex_7c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLocalRingQuotientPow
import Definitions.hex_58.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelStructurePullback
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_f8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleThickeningSquareTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PolRoot
open GlobalTheory GlobalTheory.TowerStep
variable (R : Type) [CommRing R] [IsLocalRing R] (B : Over (Sp R)) [GrpObj B] [IsCommMonObj B] (e : ℕ)

theorem GlobalTheory.TowerStep.exists_isSquare_thickMap : ∃ i₂ : (G2 (thickObj R (maximalIdeal R) e B)).left ⟶ (G2 (thickObj R (maximalIdeal R) (e + 1) B)).left,
    IsSquare (thickMap R (maximalIdeal R) e B) i₂ := by sorry
