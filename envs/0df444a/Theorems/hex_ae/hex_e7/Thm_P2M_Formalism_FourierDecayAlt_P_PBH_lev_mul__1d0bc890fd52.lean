-- Prove2me | Theorems.hex_ae.hex_e7.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_lev_mul__1d0bc890fd52
-- name    : P2M_Formalism_FourierDecayAlt_P_PBH_lev_mul__1d0bc890fd52
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:57:38.80553+00:00
-- url     : https://prove2.me/theorems/aee77436-68d0-5e4b-a8d5-0dbc955f8c63
-- title:
--   P2 M Formalism Fourier Decay Alt P PBH lev mul  1d0bc890fd52: P2 M Formalism Fourier Decay Alt P PBH lev mul  1d0bc890fd52
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBH lev mul  1d0bc890fd52 construction uses the P2 M Formalism Fourier Decay Alt P PBH lev mul  1d0bc890fd52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UwClosedSubgroup.lean#L96-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UwClosedSubgroup.lean#L96-L102

import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_35.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_25.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFactor
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_c2.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UwClosedSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_PBH_lev_mul__1d0bc890fd52 (ρ : ℕ) (a b : B.Mat k ρ) :
    D.castM (Nat.add_comm 1 ρ) (ιLev k 1 ρ (a * b)) =
      D.castM (Nat.add_comm 1 ρ) (ιLev k 1 ρ a) * D.castM (Nat.add_comm 1 ρ) (ιLev k 1 ρ b) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBH».«lev_mul'» := P2M_Formalism_FourierDecayAlt_P_PBH_lev_mul__1d0bc890fd52
