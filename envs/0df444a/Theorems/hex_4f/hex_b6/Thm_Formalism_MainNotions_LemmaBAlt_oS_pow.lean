-- Prove2me | Theorems.hex_4f.hex_b6.Thm_Formalism_MainNotions_LemmaBAlt_oS_pow
-- name    : Formalism.MainNotions.LemmaBAlt.oS_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:00:38.424324+00:00
-- url     : https://prove2.me/theorems/4fb6a909-9d5e-55e5-a9f4-2039abb65edd
-- title:
--   Lemma BAlt: o S pow
-- statement:
--   The Lemma BAlt construction uses the o S pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColStepFactor.lean#L55-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColStepFactor.lean#L55-L65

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
variable {N r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.oS_pow (p : ℕ) (pos : Fin N → ℤ) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (j : ℕ) (s s' : ℤ)
    (hs : s ≤ s') (hpos : ∀ i : Fin N, i.val < j → IsUsed mu c i → pos i ≤ s) :
    oS p pos mu c j s' = oS p pos mu c j s * p ^ (s' - s).toNat := by sorry
