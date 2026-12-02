-- Prove2me | Theorems.hex_85.hex_09.Thm_UpperTheory_V_AlgebraTools_smith_zero_one
-- name    : UpperTheory.V.AlgebraTools.smith_zero_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:47:17.159936+00:00
-- url     : https://prove2.me/theorems/8509048d-2131-4b3b-8d79-260bfa03994f
-- title:
--   Algebra Tools: smith zero one
-- statement:
--   The Algebra Tools construction uses the smith zero one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/SmithZeroOne.lean#L5-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/SmithZeroOne.lean#L5-L87

import Mathlib
import Definitions.hex_06.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_SmithZeroOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct

theorem UpperTheory.V.AlgebraTools.smith_zero_one :
    ∀ {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {F V : Type} [Field F] [Algebra A F] [IsFractionRing A F] [AddCommGroup V] [Module F V] [Module A V] [IsScalarTower A F V] [Module.Finite F V] (ϖ : A) (Y Z : Submodule A V), Irreducible ϖ → Submodule.IsLattice F Z → Y ≤ Z → maximalIdeal A • Z ≤ Y → ∃ (b : Module.Basis (Fin (Module.finrank F V)) F V) (S : Finset (Fin (Module.finrank F V))), Z = Submodule.span A (Set.range b) ∧ Y = Submodule.span A (Set.range fun i => if i ∈ S then ϖ • b i else b i) := by sorry
