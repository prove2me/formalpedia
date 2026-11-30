-- Prove2me | Theorems.hex_54.hex_2e.Thm_Formalism_MainNotions_AuxBlock8_Pf_sum_dl_add_ep_le
-- name    : Formalism.MainNotions.AuxBlock8.Pf.sum_dl_add_ep_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:12:56.116928+00:00
-- url     : https://prove2.me/theorems/542ebe8c-1b65-421a-b82e-baa6cc3c8f76
-- title:
--   Pf: sum dl add ep le
-- statement:
--   The Pf construction uses the sum dl add ep le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L326-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L326-L349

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

theorem Formalism.MainNotions.AuxBlock8.Pf.sum_dl_add_ep_le (X : Inst D L) (K : Consts) (hK : K.Nonneg) (Ce C bo : ℝ) (hCe : 0 ≤ Ce)
    (hN : GainBoundConstants K Ce C bo) (p : ℕ) (hp : p.Prime)
    (h9 : (X.ep p : ℝ) ≤ Ce * (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * Real.logb p L.sc.a) :
    ∑ t0 ∈ reps X p, dl X K p t0 + (X.ep p : ℝ) ≤ fl D L.sc C p := by sorry
