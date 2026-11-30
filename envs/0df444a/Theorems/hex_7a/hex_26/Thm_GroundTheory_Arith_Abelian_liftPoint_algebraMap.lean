-- Prove2me | Theorems.hex_7a.hex_26.Thm_GroundTheory_Arith_Abelian_liftPoint_algebraMap
-- name    : GroundTheory.Arith.Abelian.liftPoint_algebraMap
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:35:20.587728+00:00
-- url     : https://prove2.me/theorems/7a26b818-9c3c-4e37-a585-701a30f44cb7
-- title:
--   Abelian: lift Point algebra Map
-- statement:
--   The Abelian construction uses the lift Point algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FunctionFieldPoint.lean#L105-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FunctionFieldPoint.lean#L105-L108

import Mathlib
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_4d.hex_31.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FunctionFieldPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
variable {F : Type*} [Field F] (W : WeierstrassCurve F)
variable {L : Type*} [Field L] [Algebra F L] {u v : L}

theorem GroundTheory.Arith.Abelian.liftPoint_algebraMap (h : (W.baseChange L).toAffine.Equation u v)
    (hu : Transcendental F u) (a : W.toAffine.CoordinateRing) :
    liftPoint W h hu (algebraMap _ _ a) = evalAt W h a := by sorry
