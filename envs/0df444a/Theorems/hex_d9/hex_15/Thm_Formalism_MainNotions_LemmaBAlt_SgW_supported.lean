-- Prove2me | Theorems.hex_d9.hex_15.Thm_Formalism_MainNotions_LemmaBAlt_SgW_supported
-- name    : Formalism.MainNotions.LemmaBAlt.SgW_supported
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:20:59.999503+00:00
-- url     : https://prove2.me/theorems/d915ddf0-a51f-5f08-aab2-4dde8afabea0
-- title:
--   Lemma BAlt: Sg W supported
-- statement:
--   The Lemma BAlt construction uses the Sg W supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColStepFactor.lean#L74-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColStepFactor.lean#L74-L97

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

theorem Formalism.MainNotions.LemmaBAlt.SgW_supported (LL : LiftLetters (Fin N)) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (j : ℕ) :
    ∀ J, SgW ℤ LL mu c j J ∈ supported ℤ {v : Fin N × Fin (r + K) | v.1.val < j ∧ IsUsed mu c v.1} := by sorry
