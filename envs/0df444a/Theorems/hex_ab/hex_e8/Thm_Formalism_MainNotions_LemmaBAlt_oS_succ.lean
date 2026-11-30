-- Prove2me | Theorems.hex_ab.hex_e8.Thm_Formalism_MainNotions_LemmaBAlt_oS_succ
-- name    : Formalism.MainNotions.LemmaBAlt.oS_succ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:54:39.935083+00:00
-- url     : https://prove2.me/theorems/abe8735c-0795-42b8-977d-8a54a48f312b
-- title:
--   Lemma BAlt: o S succ
-- statement:
--   The Lemma BAlt construction uses the o S succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColStepFactor.lean#L39-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColStepFactor.lean#L39-L53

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
open Classical

theorem Formalism.MainNotions.LemmaBAlt.oS_succ (p : ℕ) (pos : Fin N → ℤ) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (s : ℤ) (j : ℕ) (h : j < N) :
    oS p pos mu c (j + 1) s = oS p pos mu c j s +
      (if IsCostly mu c ⟨j, h⟩ then p ^ (s - pos ⟨j, h⟩).toNat else 0) := by sorry
