-- Prove2me | Theorems.hex_7b.hex_ef.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_isCO_of_surj
-- name    : UpperTheory.V.UnitaryThreeInertia.Rel.isCO_of_surj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:32:47.091229+00:00
-- url     : https://prove2.me/theorems/7bef5b4d-c304-44b8-a1c4-b329dcaae160
-- title:
--   Rel: is CO of surj
-- statement:
--   The Rel construction uses the is CO of surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L154-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L154-L168

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel

theorem UpperTheory.V.UnitaryThreeInertia.Rel.isCO_of_surj {O A B : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] [IsLocalRing A]
    [IsLocalHom (algebraMap O A)] (hr : ∀ x : A, ∃ a : O, x - algebraMap O A a ∈ maximalIdeal A)
    [CommRing B] [Algebra O B] [Finite B] [Nontrivial B] (φ : A →ₐ[O] B) (hφ : Function.Surjective φ) :
    IsCO O B := by sorry
