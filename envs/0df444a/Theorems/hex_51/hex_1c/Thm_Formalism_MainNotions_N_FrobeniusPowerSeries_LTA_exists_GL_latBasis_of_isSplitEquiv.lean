-- Prove2me | Theorems.hex_51.hex_1c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LTA_exists_GL_latBasis_of_isSplitEquiv
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.LTA.exists_GL_latBasis_of_isSplitEquiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:24:59.424378+00:00
-- url     : https://prove2.me/theorems/511ce393-5cc9-40e1-b375-bf985cc773b0
-- title:
--   LTA: exists GL lat Basis of is Split Equiv
-- statement:
--   The LTA construction uses the exists GL lat Basis of is Split Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsGLLatBasisOfIsSplitEquiv.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsGLLatBasisOfIsSplitEquiv.lean#L38-L41

import Mathlib
import Definitions.hex_e6.hex_1d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGLLatBasisOfIsSplitEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.LTA
open PowerSeries
variable {O : Type*} [CommRing O]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.LTA.exists_GL_latBasis_of_isSplitEquiv (l : ℕ) :
    ∃ Q0 : O⟦X⟧, constantCoeff Q0 = l ∧ (1 + X : O⟦X⟧) ^ l - 1 = X * Q0 := by sorry
