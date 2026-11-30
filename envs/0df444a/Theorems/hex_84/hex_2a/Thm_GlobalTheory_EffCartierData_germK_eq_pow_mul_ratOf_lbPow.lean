-- Prove2me | Theorems.hex_84.hex_2a.Thm_GlobalTheory_EffCartierData_germK_eq_pow_mul_ratOf_lbPow
-- name    : GlobalTheory.EffCartierData.germK_eq_pow_mul_ratOf_lbPow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T14:11:22.443193+00:00
-- url     : https://prove2.me/theorems/842accdc-759b-4759-89c7-de4aa3ad9d02
-- title:
--   Eff Cartier Data: germ K eq pow mul rat Of lb Pow
-- statement:
--   The Eff Cartier Data construction uses the germ K eq pow mul rat Of lb Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/CoeNonzeroLocusCanonicalEqComplRange.lean#L777-L787
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/CoeNonzeroLocusCanonicalEqComplRange.lean#L777-L787

import Mathlib
import Definitions.hex_59.hex_9f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_DivSheaf
import Definitions.hex_10.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsRegularFnIffOfIsAffineOpen
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Theorems.hex_18.hex_5c.Thm_GlobalTheory_Cartier_IsRegularSec_secPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open Cartier
open GlobalTheory.EffCartierData
variable {X Y Z : Scheme.{0}}
variable (D D' : EffCartierData X)
variable [IsIntegral X]

theorem GlobalTheory.EffCartierData.germK_eq_pow_mul_ratOf_lbPow (n : ℕ) (V : X.Opens) [Nonempty V]
    {t : ∀ j, Γ(X, V ⊓ (lbPow D.lb n).U j)} (ht : t ∈ secOn (lbPow D.lb n) V) (j : PUnit → D.ι)
    [hj : Nonempty (V ⊓ (lbPow D.lb n).U j : X.Opens)] :
    (X.germToFunctionField (V ⊓ (lbPow D.lb n).U j)).hom (t j) =
      (X.germToFunctionField (V ⊓ (lbPow D.lb n).U j)).hom
        (resG X (inf_le_right.trans (lbPow_U D.lb n j).le) (D.f (j ⟨⟩))) ^ n *
        ratOf (D.isLB_lbPow n) (secPow D.canonical n) V t := by sorry
