-- Prove2me | Theorems.hex_72.hex_15.Thm_GroundTheory_Global_Elliptic_affinePoint_add_constMap
-- name    : GroundTheory.Global.Elliptic.affinePoint_add_constMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:02:13.044114+00:00
-- url     : https://prove2.me/theorems/7215e8b2-355f-5f7f-992b-1d82cb7f9a25
-- title:
--   Elliptic: affine Point add const Map
-- statement:
--   The Elliptic construction uses the affine Point add const Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicPoints.lean#L248-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicPoints.lean#L248-L278

import Mathlib
import Definitions.hex_e0.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicGerm
import Definitions.hex_71.hex_5e.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationGroup
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_d9.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable (L : PeriodPair)

theorem GroundTheory.Global.Elliptic.affinePoint_add_constMap (t s c : ℂ) (ht : t ≠ 0) :
    affinePoint L t s ht + constMap (weierstrassCurve L) MeroField (toPoint L c) =
      affinePoint L t (s + c) ht := by sorry
