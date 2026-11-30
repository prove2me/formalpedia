-- Prove2me | Theorems.hex_bc.hex_04.Thm_GlobalTheory_ProjModelDim_IsHolFamily_der_mul
-- name    : GlobalTheory.ProjModelDim.IsHolFamily.der_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:40:53.175717+00:00
-- url     : https://prove2.me/theorems/bc04fb4b-c20f-48d8-8fb3-102df3bb5a90
-- title:
--   Is Hol Family: der mul
-- statement:
--   The Is Hol Family construction uses the der mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/FderivEqMulOfMemSpan.lean#L104-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/FderivEqMulOfMemSpan.lean#L104-L113

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_8f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FderivEqMulOfMemSpan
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
open GlobalTheory GlobalTheory.ProjModelDim
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Scheme.{0}} {ex : E → (Sp ℂ ⟶ X)}

theorem GlobalTheory.ProjModelDim.IsHolFamily.der_mul (h : IsHolFamily ex) {U : X.Opens} {z : E} (hz : ⊤ ≤ ex z ⁻¹ᵁ U) (ξ : E)
    (f f' : Γ(X, U)) :
    h.der hz ξ (f * f') = valAt' (ex z) U f * h.der hz ξ f' + valAt' (ex z) U f' * h.der hz ξ f := by sorry
