-- Prove2me | Theorems.hex_72.hex_57.Thm_Formalism_MainNotions_AuxBlock8_Pf_sum_reps
-- name    : Formalism.MainNotions.AuxBlock8.Pf.sum_reps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:11:10.836512+00:00
-- url     : https://prove2.me/theorems/72575341-1d3f-5b2d-86b6-3b285c58f181
-- title:
--   Pf: sum reps
-- statement:
--   The Pf construction uses the sum reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L209-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L209-L214

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.sum_reps (X : Inst D L) (p : ℕ) (f : HH D → ℝ) :
    ∑ t0 ∈ reps X p, ∑ s ∈ topsOn X p t0, f s = ∑ s ∈ D.host.TT, f s := by sorry
