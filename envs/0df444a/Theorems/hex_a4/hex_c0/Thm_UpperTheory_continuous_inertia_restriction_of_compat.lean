-- Prove2me | Theorems.hex_a4.hex_c0.Thm_UpperTheory_continuous_inertia_restriction_of_compat
-- name    : UpperTheory.continuous_inertia_restriction_of_compat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:04:22.016537+00:00
-- url     : https://prove2.me/theorems/a4c0cd8a-927c-5af3-8cf5-9ce97969658f
-- title:
--   Upper Theory: continuous inertia restriction of compat
-- statement:
--   The Upper Theory construction uses the continuous inertia restriction of compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ContinuousInertiaRestrictionOfCompat.lean#L5-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ContinuousInertiaRestrictionOfCompat.lean#L5-L27

import Definitions.hex_72.hex_39.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_RecTTransport
import Definitions.hex_6c.hex_0f.Def_Development_AutomorphicArithmetic_WhittakerHecke_ContinuousInertiaRestrictionOfCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq

theorem UpperTheory.continuous_inertia_restriction_of_compat :
    ∀ {E L Ω : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Field Ω] [Algebra E L] [Algebra E Ω] [Algebra L Ω]
        [IsScalarTower E L Ω] (A : ValuationSubring Ω) (ι : Ine (F := E) A →* Ine (F := L) A),
        (∀ (t : Ine (F := E) A) (x : Ω), (ι t : G L Ω) x = (t : G E Ω) x) → Continuous ι := by sorry
