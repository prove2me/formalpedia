-- Prove2me | Theorems.hex_da.hex_cc.Thm_UpperTheory_V_Ws_exists_sign_twist_charpoly_of_not_irreducible_restriction
-- name    : UpperTheory.V.Ws.exists_sign_twist_charpoly_of_not_irreducible_restriction
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:12:35.59435+00:00
-- url     : https://prove2.me/theorems/dacce9f9-b30b-5f24-aa26-f50316632547
-- title:
--   Ws: exists sign twist charpoly of not irreducible restriction
-- statement:
--   The Ws construction uses the exists sign twist charpoly of not irreducible restriction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/StabilizerIndexBounds/ExistsSignTwistCharpolyOfNotIrreducibleRestricti.lean#L61-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/StabilizerIndexBounds/ExistsSignTwistCharpolyOfNotIrreducibleRestricti.lean#L61-L108

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_27.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_SelfTwist
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_StabilizerIndexBounds_ExistsSignTwistCharpolyOfNotIrreducibleRestricti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial Matrix UpperTheory.V

theorem UpperTheory.V.Ws.exists_sign_twist_charpoly_of_not_irreducible_restriction :
    ∀ (K G : Type) [Field K] [IsAlgClosed K] [Group G], (2 : K) ≠ 0 → ∀ r : G →* Matrix (Fin 4) (Fin 4) K, U3.MatIrr ⊤ r →
      ∀ S : Subgroup G, commutator G ≤ S → S.index ∣ 4 → ¬ U3.MatIrr S r →
      ∃ η : G →* ℤˣ, η ≠ 1 ∧ S ≤ η.ker ∧ ∀ g, (r g).charpoly = ((((η g : ℤˣ) : ℤ) : K) • r g).charpoly := by sorry
