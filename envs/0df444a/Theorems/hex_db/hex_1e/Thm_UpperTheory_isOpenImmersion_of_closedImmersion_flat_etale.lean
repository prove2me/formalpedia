-- Prove2me | Theorems.hex_db.hex_1e.Thm_UpperTheory_isOpenImmersion_of_closedImmersion_flat_etale
-- name    : UpperTheory.isOpenImmersion_of_closedImmersion_flat_etale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:44.508817+00:00
-- url     : https://prove2.me/theorems/db1ea7e6-b712-4d71-b619-a0e87216b8d0
-- title:
--   Upper Theory: is Open Immersion of closed Immersion flat etale
-- statement:
--   The Upper Theory construction uses the is Open Immersion of closed Immersion flat etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsOpenImmersionOfClosedImmersionFlatEtale.lean#L5-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsOpenImmersionOfClosedImmersionFlatEtale.lean#L5-L13

import Mathlib
import Definitions.hex_71.hex_18.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsOpenImmersionOfClosedImmersionFlatEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

theorem UpperTheory.isOpenImmersion_of_closedImmersion_flat_etale :
    ∀ {V X T : Scheme.{0}} (v : V ⟶ X) (p : X ⟶ T), Etale p → IsClosedImmersion v → Flat (v ≫ p) → LocallyOfFinitePresentation (v ≫ p) → IsOpenImmersion v := by sorry
