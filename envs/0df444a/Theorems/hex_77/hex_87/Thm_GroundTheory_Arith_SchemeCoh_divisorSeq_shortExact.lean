-- Prove2me | Theorems.hex_77.hex_87.Thm_GroundTheory_Arith_SchemeCoh_divisorSeq_shortExact
-- name    : GroundTheory.Arith.SchemeCoh.divisorSeq_shortExact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:19.117331+00:00
-- url     : https://prove2.me/theorems/7787e4f1-8b43-55cb-b6af-ce990744f1bf
-- title:
--   Scheme Coh: divisor Seq short Exact
-- statement:
--   The Scheme Coh construction uses the divisor Seq short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveCohomologySheaves.lean#L388-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveCohomologySheaves.lean#L388-L390

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_45.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafHFlasque
import Definitions.hex_a5.hex_8a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCohomologySheaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Topology
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsNormalScheme X] (D : WeilDivisor X)

theorem GroundTheory.Arith.SchemeCoh.divisorSeq_shortExact (hX : topologicalKrullDim X ≤ 1) : (divisorSeq D).ShortExact := by sorry
