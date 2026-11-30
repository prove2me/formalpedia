-- Prove2me | Theorems.hex_74.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_numerical_family_of_threshold
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.numerical_family_of_threshold
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:55:30.959185+00:00
-- url     : https://prove2.me/theorems/74976ca9-db7f-5451-b270-e262cb940b15
-- title:
--   Pf: numerical family of threshold
-- statement:
--   The Pf construction uses the numerical family of threshold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NumericalFamilyOfThreshold.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NumericalFamilyOfThreshold.lean#L26-L29

import Definitions.hex_4e.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcSize
import Definitions.hex_14.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NumericalFamilyOfThreshold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset

theorem Formalism.MainNotions.FormalGroupSystem.Pf.numerical_family_of_threshold (C₀ : ℝ) (h9 : 9 ≤ C₀) (h : nc_Need3 C₀) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) :
    ∃ C₀, Formalism.MainNotions.FormalGroupSystem.NumericalComparisonFamily Fm C₀ := by sorry
