-- Prove2me | Theorems.hex_c8.hex_b2.Thm_GlobalTheory_CMData_mem_inv_iff
-- name    : GlobalTheory.CMData.mem_inv_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:07:47.223253+00:00
-- url     : https://prove2.me/theorems/c8b2cfb2-bac1-42ee-b9d7-94084060f244
-- title:
--   CMData: mem inv iff
-- statement:
--   The CMData construction uses the mem inv iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsCmCurvesOfWeierstrassCurves.lean#L106-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsCmCurvesOfWeierstrassCurves.lean#L106-L119

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_62.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFieldCmCurvesUnitDiscriminant
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmCurvesOfWeierstrassCurves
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
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane nonZeroDivisors
open GlobalTheory
open GlobalTheory.CMData
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CMData.mem_inv_iff (𝔟 : (Ideal (𝓞 K))⁰) (x : K) :
    x ∈ ((FractionalIdeal.mk0 K 𝔟)⁻¹).1 ↔ ∀ b ∈ (𝔟 : Ideal (𝓞 K)), IsIntegral ℤ (x * (b : K)) := by sorry
