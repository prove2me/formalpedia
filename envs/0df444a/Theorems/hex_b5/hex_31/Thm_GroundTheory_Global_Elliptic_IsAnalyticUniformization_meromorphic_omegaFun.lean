-- Prove2me | Theorems.hex_b5.hex_31.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_meromorphic_omegaFun
-- name    : GroundTheory.Global.Elliptic.IsAnalyticUniformization.meromorphic_omegaFun
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:26.193325+00:00
-- url     : https://prove2.me/theorems/b5318ff9-65ed-524a-9727-4a3a57d59513
-- title:
--   Is Analytic Uniformization: meromorphic omega Fun
-- statement:
--   The Is Analytic Uniformization construction uses the meromorphic omega Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L319-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L319-L321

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

theorem GroundTheory.Global.Elliptic.IsAnalyticUniformization.meromorphic_omegaFun (hg : IsAnalyticUniformization L.lattice g) :
    Meromorphic (omegaFun g) := by sorry
