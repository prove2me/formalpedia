-- Prove2me | Theorems.hex_4b.hex_1c.Thm_GlobalTheory_EffCartierData_bijOn_poleSecs_global
-- name    : GlobalTheory.EffCartierData.bijOn_poleSecs_global
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T14:18:10.344802+00:00
-- url     : https://prove2.me/theorems/4b1c25b6-29e6-51df-beef-a5984a24232a
-- title:
--   Eff Cartier Data: bij On pole Secs global
-- statement:
--   The Eff Cartier Data construction uses the bij On pole Secs global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/CoeNonzeroLocusCanonicalEqComplRange.lean#L789-L792
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/CoeNonzeroLocusCanonicalEqComplRange.lean#L789-L792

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

theorem GlobalTheory.EffCartierData.bijOn_poleSecs_global (n : ℕ) :
    Set.BijOn (fun t => ratOf (D.isLB_lbPow n) (secPow D.canonical n) ⊤ (secOnOf t ⊤)) Set.univ
      (D.poleSecs n ⊤) := by sorry
