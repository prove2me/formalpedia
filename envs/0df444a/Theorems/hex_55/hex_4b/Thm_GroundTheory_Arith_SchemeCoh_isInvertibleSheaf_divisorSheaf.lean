-- Prove2me | Theorems.hex_55.hex_4b.Thm_GroundTheory_Arith_SchemeCoh_isInvertibleSheaf_divisorSheaf
-- name    : GroundTheory.Arith.SchemeCoh.isInvertibleSheaf_divisorSheaf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:30:48.230894+00:00
-- url     : https://prove2.me/theorems/554bb1b3-d1b5-4c97-ab2b-4f153a155ea5
-- title:
--   Scheme Coh: is Invertible Sheaf divisor Sheaf
-- statement:
--   The Scheme Coh construction uses the is Invertible Sheaf divisor Sheaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorTensor.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorTensor.lean#L18-L24

import Mathlib
import Definitions.hex_53.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheafIso
import Definitions.hex_9d.hex_1e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleSheaf
import Definitions.hex_57.hex_97.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MonoidalCategory
universe u
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsLocallyFactorial X]

theorem GroundTheory.Arith.SchemeCoh.isInvertibleSheaf_divisorSheaf (D : WeilDivisor X) :
    IsInvertibleSheaf (divisorSheaf D) := by sorry
