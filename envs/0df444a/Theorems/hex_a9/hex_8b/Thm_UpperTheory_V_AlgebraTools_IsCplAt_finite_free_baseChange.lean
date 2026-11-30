-- Prove2me | Theorems.hex_a9.hex_8b.Thm_UpperTheory_V_AlgebraTools_IsCplAt_finite_free_baseChange
-- name    : UpperTheory.V.AlgebraTools.IsCplAt.finite_free_baseChange
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:59.073088+00:00
-- url     : https://prove2.me/theorems/a98b5fa2-3486-4a97-88d0-e1e60b8cd66b
-- title:
--   Is Cpl At: finite free base Change
-- statement:
--   The Is Cpl At construction uses the finite free base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplModfree.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCplModfree.lean#L56-L63

import Mathlib
import Definitions.hex_95.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IsCplAtSelf
import Definitions.hex_c5.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplFin
import Definitions.hex_ba.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplFree
import Definitions.hex_74.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplQuot
import Definitions.hex_db.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplFlat
import Definitions.hex_d8.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FinQuotAnn
import Definitions.hex_82.hex_28.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FlatnessPrecompleteProducts
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCplModfree
import Theorems.hex_8e.hex_24.Thm_UpperTheory_Reformulated_B_FlatnessPrecompleteProducts_finite_free_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.IsCplAt.finite_free_baseChange :
    ∀ (Λ R : Type) [CommRing Λ] [IsNoetherianRing Λ] [CommRing R] [IsNoetherianRing R] [Algebra Λ R]
      (p : Ideal Λ) (q : Ideal R) (L B : Type) [CommRing L] [IsLocalRing L] [CommRing B] [IsLocalRing B]
      [Algebra Λ L] [Algebra R B] [Algebra L B] [Algebra Λ B] [IsScalarTower Λ R B] [IsScalarTower Λ L B]
      (M : Type) [AddCommGroup M] [Module R M] [Module Λ M] [IsScalarTower Λ R M] [Module.Finite Λ M] [Module.Flat Λ M],
      IsCplAt Λ p L → IsCplAt R q B → q.comap (algebraMap Λ R) = p →
      Module.Finite L (TensorProduct R B M) ∧ Module.Free L (TensorProduct R B M) := by sorry
