-- Prove2me | Theorems.hex_6b.hex_89.Thm_GroundTheory_Global_Elliptic_vcPoint_mul_apply
-- name    : GroundTheory.Global.Elliptic.vcPoint_mul_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:48:22.215153+00:00
-- url     : https://prove2.me/theorems/6b89cd2c-398a-51d9-9d2f-c71b1938e4c5
-- title:
--   Elliptic: vc Point mul apply
-- statement:
--   The Elliptic construction uses the vc Point mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L13-L27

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

theorem GroundTheory.Global.Elliptic.vcPoint_mul_apply (C D : VariableChange ℂ) {W W' W'' : WeierstrassCurve ℂ}
    (hD : D • W = W') (hC : C • W' = W'') (P : W.toAffine.Point) :
    vcPoint (C * D) (by rw [mul_smul, hD, hC]) P = vcPoint C hC (vcPoint D hD P) := by sorry
