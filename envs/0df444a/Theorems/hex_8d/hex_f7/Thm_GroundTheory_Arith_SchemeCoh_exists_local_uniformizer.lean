-- Prove2me | Theorems.hex_8d.hex_f7.Thm_GroundTheory_Arith_SchemeCoh_exists_local_uniformizer
-- name    : GroundTheory.Arith.SchemeCoh.exists_local_uniformizer
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:09:24.328997+00:00
-- url     : https://prove2.me/theorems/8df793c4-c580-483b-856a-b45fc257de32
-- title:
--   Scheme Coh: exists local uniformizer
-- statement:
--   The Scheme Coh construction uses the exists local uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L249-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorLocal.lean#L249-L284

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

theorem GroundTheory.Arith.SchemeCoh.exists_local_uniformizer (x : X) (Y : PrimeDivisor X) (hYx : Y.point ⤳ x) :
    ∃ (U : X.Opens) (_ : Nonempty U) (a : Γ(X, U)), x ∈ U ∧
      Y.ord (X.germToFunctionField U a) = 1 ∧
      ∀ Z : PrimeDivisor X, Z.point ⤳ x → Z ≠ Y → Z.ord (X.germToFunctionField U a) = 0 := by sorry
