-- Prove2me | Theorems.hex_49.hex_f4.Thm_Formalism_L2_S_Pv_AmpNZTie_normSq_tie
-- name    : Formalism.L2.S.Pv.AmpNZTie.normSq_tie
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:56:39.650963+00:00
-- url     : https://prove2.me/theorems/49f4be70-17be-5acf-b421-01105fc5ceb8
-- title:
--   Amp NZTie: norm Sq tie
-- statement:
--   The Amp NZTie construction uses the norm Sq tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/AmpNZTie.lean#L97-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/AmpNZTie.lean#L97-L122

import Definitions.hex_0f.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BetaCut
import Definitions.hex_e6.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn
import Definitions.hex_f0.hex_62.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameBlockSums
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_4b.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpBig
import Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
import Definitions.hex_c8.hex_8d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfUnfold
import Definitions.hex_53.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PeriodG
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_57.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpNZTie
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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

theorem Formalism.L2.S.Pv.AmpNZTie.normSq_tie {k0 r : ℕ} (hk2 : 2 ≤ k0 + 1) (L : LocBessel (k0 + 1) r) (hc : L.c = cStd)
    (μsec : ℂ → Matrix (Fin (k0 + 1 + 1)) (Fin (k0 + 1 + 1)) ℂ) (hsec : IsSection (k0 + 1) r L.z L.z' μsec)
    (D : Formalism.FourierDecayAlt.B.RealPlaceData (k0 + 1) r L.Wp L.Wq)
    (hD : D.z = L.z ∧ D.z' = L.z' ∧ D.π = L.π ∧ D.π' = L.π' ∧ D.μW = L.μW ∧ D.μN = L.μN ∧ D.μW' = L.μW' ∧ D.μsec = μsec)
    (F F' : Mx (k0 + 1) r → (L.Wq →L[ℂ] L.Wp)) (hFF : ∀ x ∈ UH (Hpk (k0 + 1) r), F x = F' x) :
    Formalism.FourierDecayAlt.B.normSq D F = jNorm2 L F' μsec := by sorry
