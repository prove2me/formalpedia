-- Prove2me | Theorems.hex_5f.hex_67.Thm_P2M_UpperTheory_V_abelian__algHom_ext_89c6a265d96c
-- name    : P2M_UpperTheory_V_abelian__algHom_ext_89c6a265d96c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:22:33.688991+00:00
-- url     : https://prove2.me/theorems/5f67d544-9f7f-546d-b85b-f98f660428a2
-- title:
--   P2 M Upper Theory V abelian  alg Hom ext 89c6a265d96c: P2 M Upper Theory V abelian  alg Hom ext 89c6a265d96c
-- statement:
--   The P2 M Upper Theory V abelian  alg Hom ext 89c6a265d96c construction uses the P2 M Upper Theory V abelian  alg Hom ext 89c6a265d96c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/IsCharOneOfSubsingleton.lean#L90-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/IsCharOneOfSubsingleton.lean#L90-L104

import Mathlib
import Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.abelian₂
variable {O R : Type*} [CommRing O] [CommRing R] [Algebra O R]

theorem P2M_UpperTheory_V_abelian__algHom_ext_89c6a265d96c (I : Ideal R) [IsHausdorff I R] {φ ψ : O⟦X⟧ →ₐ[O] R} (hI : φ X ∈ I)
    (h : φ X = ψ X) : φ = ψ := by sorry

alias «UpperTheory».«V».«abelian₂».«algHom_ext» := P2M_UpperTheory_V_abelian__algHom_ext_89c6a265d96c
