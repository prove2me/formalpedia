-- Prove2me | Theorems.hex_74.hex_fa.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_exists_chart
-- name    : GroundTheory.Global.Elliptic.IsAnalyticUniformization.exists_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:45:17.301163+00:00
-- url     : https://prove2.me/theorems/74fa1cbe-f9c0-56c7-a1ce-ad412b5925de
-- title:
--   Is Analytic Uniformization: exists chart
-- statement:
--   The Is Analytic Uniformization construction uses the exists chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L73-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L73-L91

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

theorem GroundTheory.Global.Elliptic.IsAnalyticUniformization.exists_chart (hg : IsAnalyticUniformization L.lattice g)
    {z : ℂ} (hz : z ∈ L.lattice) :
    ∃ U V : ℂ → ℂ, AnalyticAt ℂ U z ∧ AnalyticAt ℂ V z ∧ U z = 0 ∧ V z = 0 ∧
      ∀ᶠ w in 𝓝[≠] z, V w ≠ 0 ∧ ptX (g w) = U w / V w ∧ ptY (g w) = 1 / V w := by sorry
