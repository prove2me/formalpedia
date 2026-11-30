-- Prove2me | Theorems.hex_71.hex_c8.Thm_Formalism_MainNotions_LemmaBAlt_piS_frob
-- name    : Formalism.MainNotions.LemmaBAlt.piS_frob
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:22:12.348953+00:00
-- url     : https://prove2.me/theorems/71c82c9e-a7f0-4f3c-a089-707ff5a7acaf
-- title:
--   Lemma BAlt: pi S frob
-- statement:
--   The Lemma BAlt construction uses the pi S frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColStepFactor.lean#L159-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColStepFactor.lean#L159-L168

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Definitions.hex_a6.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColStepFactor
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
variable (p : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.piS_frob [CharP (FF O) p] (pos : Fin N → ℤ) (s s' : ℤ) (hs : s ≤ s') (V : Set (Fin N × Fin (r + K)))
    (hV : ∀ v ∈ V, pos v.1 ≤ s) (f : MvPolynomial (Fin N × Fin (r + K)) ℤ) (hf : f ∈ supported ℤ V) :
    (piS p O pos s f) ^ (p ^ (s' - s).toNat) = piS p O pos s' f := by sorry
