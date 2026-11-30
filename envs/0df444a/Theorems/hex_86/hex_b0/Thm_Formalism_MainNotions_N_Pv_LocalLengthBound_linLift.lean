-- Prove2me | Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_linLift
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.linLift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:17:56.381133+00:00
-- url     : https://prove2.me/theorems/86b01289-9083-5cf6-bd61-4a1d08d2b367
-- title:
--   Local Length Bound: lin Lift
-- statement:
--   The Local Length Bound construction uses the lin Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/PchainDN.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/PchainDN.lean#L13-L25

import Definitions.hex_9f.hex_4e.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_PchainDNAlt
import Definitions.hex_6d.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_PchainDN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
variable {O : Type} [CommRing O] {A M : Type} [AddCommGroup A] [Module O A] [AddCommGroup M]
  [Module O M]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.linLift (K : Submodule O M) (R : A → M → Prop) (hex : ∀ a, ∃ x, R a x)
    (hadd : ∀ a a' x x', R a x → R a' x' → R (a + a') (x + x'))
    (hsmul : ∀ (o : O) a x, R a x → R (o • a) (o • x))
    (huniq : ∀ a x x', R a x → R a x' → x - x' ∈ K) :
    ∃ ψ : A →ₗ[O] M ⧸ K, ∀ a, ∃ x, R a x ∧ ψ a = K.mkQ x := by sorry
