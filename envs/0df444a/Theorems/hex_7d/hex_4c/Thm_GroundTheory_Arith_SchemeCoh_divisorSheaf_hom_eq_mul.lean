-- Prove2me | Theorems.hex_7d.hex_4c.Thm_GroundTheory_Arith_SchemeCoh_divisorSheaf_hom_eq_mul
-- name    : GroundTheory.Arith.SchemeCoh.divisorSheaf_hom_eq_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:35:25.245453+00:00
-- url     : https://prove2.me/theorems/7d4c41c1-ea05-4c59-a760-0b2c9aaa3dfb
-- title:
--   Scheme Coh: divisor Sheaf hom eq mul
-- statement:
--   The Scheme Coh construction uses the divisor Sheaf hom eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorSheafIso.lean#L182-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorSheafIso.lean#L182-L230

import Mathlib
import Definitions.hex_21.hex_85.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheaf
import Definitions.hex_53.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheafIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsLocallyFactorial X]

theorem GroundTheory.Arith.SchemeCoh.divisorSheaf_hom_eq_mul {D E : WeilDivisor X} (φ : divisorSheaf D ⟶ divisorSheaf E) :
    ∃ c : X.functionField, ∀ (V : (Opens X)ᵒᵖ) (f : divisorSections D V.unop) (y : V.unop),
      ((φ.val.app V).hom f : divisorSections E V.unop).1 y = f.1 y * c := by sorry
