-- Prove2me | Theorems.hex_68.hex_e5.Thm_GroundTheory_Arith_SchemeCoh_constToQuot_isLocallySurjective
-- name    : GroundTheory.Arith.SchemeCoh.constToQuot_isLocallySurjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:29:41.954691+00:00
-- url     : https://prove2.me/theorems/68e58d26-0468-598d-99c5-bcd192ea9db5
-- title:
--   Scheme Coh: const To Quot is Locally Surjective
-- statement:
--   The Scheme Coh construction uses the const To Quot is Locally Surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveCohomologySheaves.lean#L313-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveCohomologySheaves.lean#L313-L353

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

theorem GroundTheory.Arith.SchemeCoh.constToQuot_isLocallySurjective (hX : topologicalKrullDim X ≤ 1) :
    TopCat.Presheaf.IsLocallySurjective (constToQuot D).hom := by sorry
