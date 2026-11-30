-- Prove2me | Theorems.hex_84.hex_78.Thm_GlobalTheory_WeierstrassCurve_existsUnique_iso_pull_originLB
-- name    : GlobalTheory.WeierstrassCurve.existsUnique_iso_pull_originLB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:19:47.711437+00:00
-- url     : https://prove2.me/theorems/84787110-512b-52eb-854b-f414a4d9bd8a
-- title:
--   Weierstrass Curve: exists Unique iso pull origin LB
-- statement:
--   The Weierstrass Curve construction uses the exists Unique iso pull origin LB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/ExistsUniqueEqConstMulOriginSec.lean#L579-L590
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/ExistsUniqueEqConstMulOriginSec.lean#L579-L590

import Mathlib
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_54.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_SpecMapAwayFnEquivAwayChart
import Definitions.hex_52.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulOriginSec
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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus RelAmple powOver)
open GlobalTheory.TangentOrigin GlobalTheory.LBGerm
open GlobalTheory
open GlobalTheory.WeierstrassCurve
open LB
variable {R : Type} [CommRing R] (W : WeierstrassCurve R)
variable {R' : Type} [CommRing R'] {W' : WeierstrassCurve R'} (f : R →+* R') (h : W.map f = W')

theorem GlobalTheory.WeierstrassCurve.existsUnique_iso_pull_originLB :
    ∃! w : LB.Iso (originLB W') ((originLB W).pull (mapHom W f h)), w.IsGen ∧
      Cartier.SecMaps w (originSec W') (Cartier.secPull (originSec W) (mapHom W f h)) := by sorry
