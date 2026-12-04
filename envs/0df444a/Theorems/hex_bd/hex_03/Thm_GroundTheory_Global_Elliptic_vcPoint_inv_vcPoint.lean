-- Prove2me | Theorems.hex_bd.hex_03.Thm_GroundTheory_Global_Elliptic_vcPoint_inv_vcPoint
-- name    : GroundTheory.Global.Elliptic.vcPoint_inv_vcPoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:48:17.447685+00:00
-- url     : https://prove2.me/theorems/bd03d892-6213-5b0a-94d4-73a5add3d38a
-- title:
--   Elliptic: vc Point inv vc Point
-- statement:
--   The Elliptic construction uses the vc Point inv vc Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformizationClassification.lean#L29-L36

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

theorem GroundTheory.Global.Elliptic.vcPoint_inv_vcPoint (C : VariableChange ℂ) {W W' : WeierstrassCurve ℂ} (h : C • W = W')
    (P : W.toAffine.Point) :
    vcPoint C⁻¹ (by rw [← h, inv_smul_smul]) (vcPoint C h P) = P := by sorry
