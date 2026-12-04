-- Prove2me | Theorems.hex_c1.hex_71.Thm_GroundTheory_Global_Elliptic_range_endConst_weierstrassCurve
-- name    : GroundTheory.Global.Elliptic.range_endConst_weierstrassCurve
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:29:11.918466+00:00
-- url     : https://prove2.me/theorems/c1710895-4c09-589e-b106-21b811690237
-- title:
--   Elliptic: range end Const weierstrass Curve
-- statement:
--   The Elliptic construction uses the range end Const weierstrass Curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionIso.lean#L192-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionIso.lean#L192-L201

import Mathlib
import Definitions.hex_97.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_50.hex_dd.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantSurjective
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
universe u
variable {E : WeierstrassCurve ℂ} [E.IsElliptic]

theorem GroundTheory.Global.Elliptic.range_endConst_weierstrassCurve (L : PeriodPair) :
    (endConst (weierstrassCurve L)).range = latticeEnd L := by sorry
