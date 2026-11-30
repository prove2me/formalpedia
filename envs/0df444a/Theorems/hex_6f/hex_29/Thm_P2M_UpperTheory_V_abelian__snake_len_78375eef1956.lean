-- Prove2me | Theorems.hex_6f.hex_29.Thm_P2M_UpperTheory_V_abelian__snake_len_78375eef1956
-- name    : P2M_UpperTheory_V_abelian__snake_len_78375eef1956
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:27:31.056223+00:00
-- url     : https://prove2.me/theorems/6f292b9f-c121-5317-9b2f-330b30f0d53a
-- title:
--   P2 M Upper Theory V abelian  snake len 78375eef1956: P2 M Upper Theory V abelian  snake len 78375eef1956
-- statement:
--   The P2 M Upper Theory V abelian  snake len 78375eef1956 construction uses the P2 M Upper Theory V abelian  snake len 78375eef1956 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/SnakeLen.lean#L51-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/SnakeLen.lean#L51-L146

import Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_SnakeLen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries IsLocalRing UpperTheory.V.abelian₂
open IsDiscreteValuationRing (addVal)
open scoped Pointwise TensorProduct Topology

theorem P2M_UpperTheory_V_abelian__snake_len_78375eef1956 :
    ∀ (R : Type) [CommRing R] (g : R) (A B D : Type) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
      (i : A →ₗ[R] B) (j : B →ₗ[R] D), Function.Injective i → Function.Surjective j → Function.Exact i j →
      invLen g A + invLen g D + coinvLen g B = invLen g B + coinvLen g A + coinvLen g D ∧
        invLen g B ≤ invLen g A + invLen g D ∧ coinvLen g B ≤ coinvLen g A + coinvLen g D ∧
        invLen g A ≤ invLen g B ∧ coinvLen g D ≤ coinvLen g B ∧
        coinvLen g A ≤ invLen g D + coinvLen g B ∧ invLen g D ≤ invLen g B + coinvLen g A := by sorry

alias «UpperTheory».«V».«abelian₂».«snake_len» := P2M_UpperTheory_V_abelian__snake_len_78375eef1956
