-- Prove2me | Theorems.hex_8e.hex_24.Thm_UpperTheory_Reformulated_B_FlatnessPrecompleteProducts_finite_free_baseChange
-- name    : UpperTheory.Reformulated.B.FlatnessPrecompleteProducts.finite_free_baseChange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:51:47.535935+00:00
-- url     : https://prove2.me/theorems/8e2417e8-afcb-4b05-8b82-96b2c862de17
-- title:
--   Flatness Precomplete Products: finite free base Change
-- statement:
--   The Flatness Precomplete Products construction uses the finite free base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FlatnessPrecompleteProducts.lean#L336-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FlatnessPrecompleteProducts.lean#L336-L394

import Mathlib
import Definitions.hex_95.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IsCplAtSelf
import Definitions.hex_82.hex_28.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FlatnessPrecompleteProducts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct

theorem UpperTheory.Reformulated.B.FlatnessPrecompleteProducts.finite_free_baseChange :
    ∀ (Λ R : Type) [inst : CommRing Λ] [IsNoetherianRing Λ] [inst_2 : CommRing R] [IsNoetherianRing R]
      [inst_4 : Algebra Λ R] (p : Ideal Λ) (q : Ideal R) (L B : Type) [inst_5 : CommRing L] [inst_6 : IsLocalRing L]
      [inst_7 : CommRing B] [inst_8 : IsLocalRing B] [inst_9 : Algebra Λ L] [inst_10 : Algebra R B] [inst_11 : Algebra L B]
      [inst_12 : Algebra Λ B] [IsScalarTower Λ R B] [IsScalarTower Λ L B] (M : Type) [inst_15 : AddCommGroup M]
      [inst_16 : _root_.Module R M] [inst_17 : _root_.Module Λ M] [IsScalarTower Λ R M] [Module.Finite Λ M]
      [Module.Flat Λ M],
      UpperTheory.V.AlgebraTools.IsCplAt Λ p L →
        UpperTheory.V.AlgebraTools.IsCplAt R q B →
          Ideal.comap (Algebra.algebraMap Λ R) q = p →
            Module.Finite L (TensorProduct R B M) ∧ Module.Free L (TensorProduct R B M) := by sorry
