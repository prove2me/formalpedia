-- Prove2me | Theorems.hex_d9.hex_7d.Thm_Formalism_L2_S_Pv_AmpNZTie_normSq_ne_of_beta
-- name    : Formalism.L2.S.Pv.AmpNZTie.normSq_ne_of_beta
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:14:39.991159+00:00
-- url     : https://prove2.me/theorems/d97d96f6-2327-5d2c-a035-906760a634c8
-- title:
--   Amp NZTie: norm Sq ne of beta
-- statement:
--   The Amp NZTie construction uses the norm Sq ne of beta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/AmpNZTie.lean#L366-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/AmpNZTie.lean#L366-L393

import Definitions.hex_57.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpNZTie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.AmpNZTie
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus Formalism.MainNotions.S.Pv.Frames Formalism.MainNotions.S.Pv.LemmaJ
variable {k r : ℕ}

theorem Formalism.L2.S.Pv.AmpNZTie.normSq_ne_of_beta {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (D : Formalism.FourierDecayAlt.B.RealPlaceData k r Wp Wq) (F : Mx k r → (Wq →L[ℂ] Wp))
    (h : Formalism.FourierDecayAlt.B.beta D F F ≠ 0) : Formalism.FourierDecayAlt.B.normSq D F ≠ 0 := by sorry
