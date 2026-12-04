-- Prove2me | Theorems.hex_8b.hex_99.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_meromorphic_ptX
-- name    : GroundTheory.Global.Elliptic.IsAnalyticUniformization.meromorphic_ptX
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:45:23.520369+00:00
-- url     : https://prove2.me/theorems/8b99c25f-8b8a-57e1-8dd8-f6b4fb2bac26
-- title:
--   Is Analytic Uniformization: meromorphic pt X
-- statement:
--   The Is Analytic Uniformization construction uses the meromorphic pt X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L93-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L93-L100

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

theorem GroundTheory.Global.Elliptic.IsAnalyticUniformization.meromorphic_ptX (hg : IsAnalyticUniformization L.lattice g) :
    Meromorphic fun w ↦ ptX (g w) := by sorry
