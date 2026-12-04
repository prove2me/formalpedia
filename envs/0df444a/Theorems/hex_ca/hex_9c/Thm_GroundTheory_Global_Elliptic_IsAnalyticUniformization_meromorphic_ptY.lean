-- Prove2me | Theorems.hex_ca.hex_9c.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_meromorphic_ptY
-- name    : GroundTheory.Global.Elliptic.IsAnalyticUniformization.meromorphic_ptY
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:45:19.552301+00:00
-- url     : https://prove2.me/theorems/ca9c59d3-8e01-554b-a8e7-4c476fd06b45
-- title:
--   Is Analytic Uniformization: meromorphic pt Y
-- statement:
--   The Is Analytic Uniformization construction uses the meromorphic pt Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L102-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L102-L109

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}

theorem GroundTheory.Global.Elliptic.IsAnalyticUniformization.meromorphic_ptY (hg : IsAnalyticUniformization L.lattice g) :
    Meromorphic fun w ↦ ptY (g w) := by sorry
