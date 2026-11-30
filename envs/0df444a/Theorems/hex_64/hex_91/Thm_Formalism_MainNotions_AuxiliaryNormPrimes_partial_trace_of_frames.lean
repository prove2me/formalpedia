-- Prove2me | Theorems.hex_64.hex_91.Thm_Formalism_MainNotions_AuxiliaryNormPrimes_partial_trace_of_frames
-- name    : Formalism.MainNotions.AuxiliaryNormPrimes.partial_trace_of_frames
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:54:00.320133+00:00
-- url     : https://prove2.me/theorems/649151ca-d033-55ac-b3b6-12ac10262c73
-- title:
--   Auxiliary Norm Primes: partial trace of frames
-- statement:
--   The Auxiliary Norm Primes construction uses the partial trace of frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AbsoluteAmplitudeSecondOfSource.lean#L318-L451
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AbsoluteAmplitudeSecondOfSource.lean#L318-L451

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge
open scoped ENNReal

theorem Formalism.MainNotions.AuxiliaryNormPrimes.partial_trace_of_frames (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn C1 Ca Ch Cf Cs Cs' Cβ Cb C : ℝ)
    (hAmp : AmpIsBessel D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 Ca) (hFr : FrameChange D Ch Cs Cn Cf)
    (hStd : StdOfHyp D large₂ C' Cl Cg cb Cu cT CT C0 Ch Cs Cs' Cβ) (hTF : TFrameOfHyp D large₂ C' Cl Cg cb Cu cT CT C0) (hG : GfOfRelPt D)
    (h47 : OnePlaceEstimates.UniformityTheoremBPrime D Ch Cn Cs Cs' Cb) (hβ : 1 ≤ Cβ) (hCb : 0 ≤ Cb)
    (hC : ∀ x : ℝ, 1 ≤ x →
      large₂.sc.b ^ (Ca * (D.R.m : ℝ) ^ 2) * ((large₂.sc.b ^ Cβ) ^ (Cf * (D.R.m : ℝ) ^ 2) *
        ((large₂.sc.b ^ Cβ) ^ (Cb * (D.R.m : ℝ) ^ 4) *
          ((large₂.sc.b ^ Cβ) ^ (Cf * (D.R.m : ℝ) ^ 2) * x) ^ (Cb * (D.R.m : ℝ) ^ 2))) ≤
      large₂.sc.b ^ (C * (D.R.m : ℝ) ^ 4) * x ^ (C * (D.R.m : ℝ) ^ 2)) :
    AuxiliaryNormPrimes.PlancherelBoundOneParameter D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 C := by sorry
