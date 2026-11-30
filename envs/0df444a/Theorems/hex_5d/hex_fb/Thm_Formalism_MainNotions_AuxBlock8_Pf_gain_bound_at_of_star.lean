-- Prove2me | Theorems.hex_5d.hex_fb.Thm_Formalism_MainNotions_AuxBlock8_Pf_gain_bound_at_of_star
-- name    : Formalism.MainNotions.AuxBlock8.Pf.gain_bound_at_of_star
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:54:24.254174+00:00
-- url     : https://prove2.me/theorems/5dfbeb65-77de-54c0-b898-ffac5af939dd
-- title:
--   Pf: gain bound at of star
-- statement:
--   The Pf construction uses the gain bound at of star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L619-L728
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L619-L728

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

theorem Formalism.MainNotions.AuxBlock8.Pf.gain_bound_at_of_star (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (hK : K.Nonneg) (Ce C bo : ℝ) (hCe : 0 ≤ Ce)
    (hN : GainBoundConstants K Ce C bo)
    (h9 : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ L.sc.X'' D.R.n →
      (X.ep p : ℝ) ≤ Ce * (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * Real.logb p L.sc.a)
    (a b : HH D → ℤ) (hW : InWin L a b)
    (hStar : ∀ p, Cand D L K p → ∀ t0 ∈ goodReps X p, ∀ j ∈ SizeData₂.lifts D, StarAt X K C bo a b p j t0) :
    GainBoundAtPairUniform X K C bo a b := by sorry
