-- Prove2me | Theorems.hex_4d.hex_f4.Thm_Formalism_MainNotions_AuxBlock8_Pf_noop
-- name    : Formalism.MainNotions.AuxBlock8.Pf.noop
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:54:36.12512+00:00
-- url     : https://prove2.me/theorems/4df44fd1-5f8f-513c-aa80-280e0dd0614b
-- title:
--   Pf: noop
-- statement:
--   The Pf construction uses the noop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L436-L467
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L436-L467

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

theorem Formalism.MainNotions.AuxBlock8.Pf.noop (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (hK : K.Nonneg) (Ce C bo : ℝ) (hCe : 0 ≤ Ce)
    (hN : GainBoundConstants K Ce C bo) (a b : HH D → ℤ) (hW : InWin L a b) (p : ℕ) (hp : p.Prime)
    (h9 : (X.ep p : ℝ) ≤ Ce * (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * Real.logb p L.sc.a)
    (hEx : ∀ j ∈ SizeData₂.lifts D, ∀ s ∈ D.host.TT, ∀ e, Excl D p s e →
      (a s : ℝ) / (p : ℝ) ^ e ≤ fill X b j (partner D p s e)) :
    (∑ j ∈ SizeData₂.lifts D, ∑ s ∈ D.host.TT, (askP X a b p j s - lo K L C bo p)) - (D.R.m : ℝ) * fl D L.sc C p ≤
      ∑ j ∈ SizeData₂.lifts D, ∑ t0 ∈ reps X p, max (g0 X K a b p j t0) 0 := by sorry
