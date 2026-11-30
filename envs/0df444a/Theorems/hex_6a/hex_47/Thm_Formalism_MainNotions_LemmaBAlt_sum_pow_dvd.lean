-- Prove2me | Theorems.hex_6a.hex_47.Thm_Formalism_MainNotions_LemmaBAlt_sum_pow_dvd
-- name    : Formalism.MainNotions.LemmaBAlt.sum_pow_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:16:49.121166+00:00
-- url     : https://prove2.me/theorems/6a47dc5d-167c-55df-a800-be09f44abd6f
-- title:
--   Lemma BAlt: sum pow dvd
-- statement:
--   The Lemma BAlt construction uses the sum pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/SelfDualLatticesOneOrbit.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/SelfDualLatticesOneOrbit.lean#L14-L25

import Definitions.hex_cb.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_NmHContrPos
import Definitions.hex_5b.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ExteriorWedgeSqZero
import Definitions.hex_14.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_SelfDualLatticesOneOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {A : Type*} [CommRing A]

theorem Formalism.MainNotions.LemmaBAlt.sum_pow_dvd (p : ℕ) (hp : p.Prime) (e : ℕ) {ι' : Type*} (s : Finset ι') (a : ι' → A) :
    (p : A) ∣ (∑ i ∈ s, a i) ^ (p ^ e) - ∑ i ∈ s, a i ^ (p ^ e) := by sorry
