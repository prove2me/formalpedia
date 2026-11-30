-- Prove2me | Theorems.hex_ba.hex_16.Thm_Formalism_MainNotions_AuxBlock8_Pf_kappa_nonneg_and_mean_bound
-- name    : Formalism.MainNotions.AuxBlock8.Pf.kappa_nonneg_and_mean_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:08:57.334039+00:00
-- url     : https://prove2.me/theorems/ba16f9a0-591e-5a44-a6e6-d7e64df2b610
-- title:
--   Pf: kappa nonneg and mean bound
-- statement:
--   The Pf construction uses the kappa nonneg and mean bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SlopeEstimateOfLemmaBSlopeLine.lean#L199-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SlopeEstimateOfLemmaBSlopeLine.lean#L199-L210

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.kappa_nonneg_and_mean_bound (X : Inst D L) (K : Consts) (Cm : ℝ) (h8 : adm8 D L X K Cm) (N : NumMean D L K Cm)
    (hI : RestHypI X K) (hρ : rho D K L.sc ≤ rhoB D K L.sc) (p : ℕ) (hc : Cand D L K p) (hp : L.sc.p0 D.R.k ≤ (p : ℝ)) (t0 : HH D)
    (ht0 : t0 ∈ goodReps X p) :
    (∀ a b, 0 ≤ X.kapI p (addOrderOf (hP D p)) (topsPos D p t0) a b) ∧
    meanLoc D K L.sc (addOrderOf (hP D p)) (topsPos D p t0) (X.kapI p (addOrderOf (hP D p)) (topsPos D p t0)) ≤
      Cm * ((topsPos D p t0).card : ℝ) * (N1 L.sc : ℝ) / L.sc.x ^ (Scale.A / 2) := by sorry
