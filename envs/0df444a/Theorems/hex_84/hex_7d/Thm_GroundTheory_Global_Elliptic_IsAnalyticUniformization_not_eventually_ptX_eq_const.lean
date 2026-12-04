-- Prove2me | Theorems.hex_84.hex_7d.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_not_eventually_ptX_eq_const
-- name    : GroundTheory.Global.Elliptic.IsAnalyticUniformization.not_eventually_ptX_eq_const
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:20.99348+00:00
-- url     : https://prove2.me/theorems/847d8e92-05b8-5711-b7f2-428c0df4704d
-- title:
--   Is Analytic Uniformization: not eventually pt X eq const
-- statement:
--   The Is Analytic Uniformization construction uses the not eventually pt X eq const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L373-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L373-L400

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

theorem GroundTheory.Global.Elliptic.IsAnalyticUniformization.not_eventually_ptX_eq_const
    (hg : IsAnalyticUniformization L.lattice g) (c : ℂ) :
    ¬ (fun z ↦ ptX (g z)) =ᶠ[codiscrete ℂ] fun _ ↦ c := by sorry
