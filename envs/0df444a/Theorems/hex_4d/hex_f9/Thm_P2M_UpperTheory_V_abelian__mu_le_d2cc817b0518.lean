-- Prove2me | Theorems.hex_4d.hex_f9.Thm_P2M_UpperTheory_V_abelian__mu_le_d2cc817b0518
-- name    : P2M_UpperTheory_V_abelian__mu_le_d2cc817b0518
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:42:01.588103+00:00
-- url     : https://prove2.me/theorems/4df940f5-cf2a-5fa5-9e69-cc91af3d842d
-- title:
--   P2 M Upper Theory V abelian  mu le d2cc817b0518: P2 M Upper Theory V abelian  mu le d2cc817b0518
-- statement:
--   The P2 M Upper Theory V abelian  mu le d2cc817b0518 construction uses the P2 M Upper Theory V abelian  mu le d2cc817b0518 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/IsCharOneOfSubsingleton.lean#L158-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/IsCharOneOfSubsingleton.lean#L158-L158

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
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem P2M_UpperTheory_V_abelian__mu_le_d2cc817b0518 (f : O⟦X⟧) (n : ℕ) : mu f ≤ IsDiscreteValuationRing.addVal O (coeff n f) := by sorry

alias «UpperTheory».«V».«abelian₂».«mu_le» := P2M_UpperTheory_V_abelian__mu_le_d2cc817b0518
