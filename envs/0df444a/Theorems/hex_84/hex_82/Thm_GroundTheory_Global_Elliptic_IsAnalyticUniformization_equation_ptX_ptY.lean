-- Prove2me | Theorems.hex_84.hex_82.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_equation_ptX_ptY
-- name    : GroundTheory.Global.Elliptic.IsAnalyticUniformization.equation_ptX_ptY
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:45:17.698151+00:00
-- url     : https://prove2.me/theorems/8482e48f-02db-54be-be01-f7f0cb53f647
-- title:
--   Is Analytic Uniformization: equation pt X pt Y
-- statement:
--   The Is Analytic Uniformization construction uses the equation pt X pt Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L115-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L115-L121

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

theorem GroundTheory.Global.Elliptic.IsAnalyticUniformization.equation_ptX_ptY (hg : IsAnalyticUniformization L.lattice g)
    {z : ℂ} (hz : z ∉ L.lattice) :
    ptY (g z) ^ 2 = ptX (g z) ^ 3 + (weierstrassCurve L').a₄ * ptX (g z) + (weierstrassCurve L').a₆ := by sorry
