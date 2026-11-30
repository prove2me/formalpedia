-- Prove2me | Theorems.hex_80.hex_59.Thm_GroundTheory_Arith_SchemeCoh_isLocallyFactorial_of_dim_le_one
-- name    : GroundTheory.Arith.SchemeCoh.isLocallyFactorial_of_dim_le_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:50:02.067691+00:00
-- url     : https://prove2.me/theorems/8059add1-1dc1-526c-bc61-8ac2d9a20234
-- title:
--   Scheme Coh: is Locally Factorial of dim le one
-- statement:
--   The Scheme Coh construction uses the is Locally Factorial of dim le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveProper.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveProper.lean#L18-L32

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
import Definitions.hex_fb.hex_75.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Order Topology
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh

theorem GroundTheory.Arith.SchemeCoh.isLocallyFactorial_of_dim_le_one {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormalScheme X] (hX : topologicalKrullDim X ≤ 1) : IsLocallyFactorial X := by sorry
