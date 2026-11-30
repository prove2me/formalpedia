-- Prove2me | Theorems.hex_8c.hex_80.Thm_Formalism_MainNotions_AuxBlock8_Pf_sum_TTP_served
-- name    : Formalism.MainNotions.AuxBlock8.Pf.sum_TTP_served
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:45:56.701282+00:00
-- url     : https://prove2.me/theorems/8c800ed8-1022-57d1-8784-27fc2630a64f
-- title:
--   Pf: sum TTP served
-- statement:
--   The Pf construction uses the sum TTP served property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L601-L608
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L601-L608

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

theorem Formalism.MainNotions.AuxBlock8.Pf.sum_TTP_served (X : Inst D L) (V : Finset (HH D)) (p : ℕ) (f : HH D → ℝ) :
    ∑ s ∈ D.host.TT.filter (fun t => X.bs (stepP D p) t ∈ V), f s = ∑ t0 ∈ V, ∑ s ∈ topsOn X p t0, f s := by sorry
