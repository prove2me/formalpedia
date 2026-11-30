-- Prove2me | Theorems.hex_51.hex_64.Thm_GroundTheory_Global_Elliptic_map_affineComp_affinePoint
-- name    : GroundTheory.Global.Elliptic.map_affineComp_affinePoint
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:01:28.975897+00:00
-- url     : https://prove2.me/theorems/51642dbe-b069-5d17-b397-4d289aa83a30
-- title:
--   Elliptic: map affine Comp affine Point
-- statement:
--   The Elliptic construction uses the map affine Comp affine Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicPoints.lean#L206-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicPoints.lean#L206-L213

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

theorem GroundTheory.Global.Elliptic.map_affineComp_affinePoint (t s t' s' : ℂ) (ht : t ≠ 0) (ht' : t' ≠ 0) :
    Point.map (affineComp t' s' ht') (affinePoint L t s ht) =
      affinePoint L (t * t') (t * s' + s) (mul_ne_zero ht ht') := by sorry
