-- Prove2me | Theorems.hex_c3.hex_8e.Thm_GroundTheory_Arith_SchemeCoh_exists_section_of_ord_nonneg
-- name    : GroundTheory.Arith.SchemeCoh.exists_section_of_ord_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:43:41.74669+00:00
-- url     : https://prove2.me/theorems/c38e548f-d71e-4e5e-a587-8c5c6bf6eeef
-- title:
--   Scheme Coh: exists section of ord nonneg
-- statement:
--   The Scheme Coh construction uses the exists section of ord nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L426-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L426-L459

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsLocallyNoetherian X] [IsLocallyFactorial X]

theorem GroundTheory.Arith.SchemeCoh.exists_section_of_ord_nonneg (V : X.Opens) [Nonempty V] (f : X.functionField)
    (h : ∀ Z : PrimeDivisor X, Z.point ∈ V → 0 ≤ Z.ord f) :
    ∃ s : Γ(X, V), X.germToFunctionField V s = f := by sorry
