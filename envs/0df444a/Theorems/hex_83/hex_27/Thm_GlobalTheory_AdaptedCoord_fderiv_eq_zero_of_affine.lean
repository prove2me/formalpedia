-- Prove2me | Theorems.hex_83.hex_27.Thm_GlobalTheory_AdaptedCoord_fderiv_eq_zero_of_affine
-- name    : GlobalTheory.AdaptedCoord.fderiv_eq_zero_of_affine
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T10:54:24.803843+00:00
-- url     : https://prove2.me/theorems/8327af38-d722-49be-83a6-2f84abc67786
-- title:
--   Adapted Coord: fderiv eq zero of affine
-- statement:
--   The Adapted Coord construction uses the fderiv eq zero of affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/FderivEqZeroOfAffine.lean#L84-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/FderivEqZeroOfAffine.lean#L84-L131

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_3e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FderivEqZeroOfAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory
open GlobalTheory.AdaptedCoord
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)

theorem GlobalTheory.AdaptedCoord.fderiv_eq_zero_of_affine {U : A.left.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ (u.ex 0).left ⁻¹ᵁ U)
    (w : Fin g → ℂ) (hw : dirDeriv u h w = 0) (V : A.left.Opens) (f : Γ(A.left, V))
    (hV : ⊤ ≤ (u.ex 0).left ⁻¹ᵁ V) : fderiv ℂ (fun z => valAt' (u.ex z).left V f) 0 w = 0 := by sorry
