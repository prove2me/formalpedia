-- Prove2me | Theorems.hex_a6.hex_56.Thm_UpperTheory_V_Ws_Tw_extIdeal
-- name    : UpperTheory.V.Ws.Tw.extIdeal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:40:21.032239+00:00
-- url     : https://prove2.me/theorems/a65663ee-0608-5c61-aa2b-a5bc06018ce5
-- title:
--   Tw: ext Ideal
-- statement:
--   The Tw construction uses the ext Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FrobeniusDensity/ExtIdeal.lean#L71-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FrobeniusDensity/ExtIdeal.lean#L71-L131

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_01.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusDensity_ExtIdeal
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.Tw.extIdeal :
    ∀ (K : Type) [Field K] [NumberField K] (𝔪 : Ideal (𝓞 K)), 𝔪 ≠ ⊥ → ∀ (k : Type) [Field k] [IsAlgClosed k] (g : 𝓞 K → kˣ), (∀ a b, a ≠ 0 → b ≠ 0 → IsCoprime (Ideal.span {a}) 𝔪 → IsCoprime (Ideal.span {b}) 𝔪 → g (a * b) = g a * g b) → (∀ u : (𝓞 K)ˣ, g u = 1) → ∃ f : Ideal (𝓞 K) → kˣ, (∀ I J, I ≠ ⊥ → J ≠ ⊥ → IsCoprime I 𝔪 → IsCoprime J 𝔪 → f (I * J) = f I * f J) ∧ ∀ a, a ≠ 0 → IsCoprime (Ideal.span {a}) 𝔪 → f (Ideal.span {a}) = g a := by sorry
