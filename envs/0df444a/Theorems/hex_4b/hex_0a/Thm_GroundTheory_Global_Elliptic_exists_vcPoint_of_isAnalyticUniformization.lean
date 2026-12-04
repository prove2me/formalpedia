-- Prove2me | Theorems.hex_4b.hex_0a.Thm_GroundTheory_Global_Elliptic_exists_vcPoint_of_isAnalyticUniformization
-- name    : GroundTheory.Global.Elliptic.exists_vcPoint_of_isAnalyticUniformization
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:07.608294+00:00
-- url     : https://prove2.me/theorems/4b0a753a-3ec3-5622-94b3-b74853dddb41
-- title:
--   Elliptic: exists vc Point of is Analytic Uniformization
-- statement:
--   The Elliptic construction uses the exists vc Point of is Analytic Uniformization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L512-L532
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L512-L532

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
variable {E : WeierstrassCurve ℂ} [E.IsElliptic] {L : PeriodPair}

theorem GroundTheory.Global.Elliptic.exists_vcPoint_of_isAnalyticUniformization {f : ℂ →+ E.toAffine.Point}
    (hf : IsAnalyticUniformization L.lattice f) :
    ∃ (C : VariableChange ℂ) (h : C • weierstrassCurve L = E), ∀ z, f z = vcPoint C h (toPoint L z) := by sorry
