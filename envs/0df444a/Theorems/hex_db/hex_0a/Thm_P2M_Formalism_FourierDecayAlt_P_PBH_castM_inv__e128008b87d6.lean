-- Prove2me | Theorems.hex_db.hex_0a.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_castM_inv__e128008b87d6
-- name    : P2M_Formalism_FourierDecayAlt_P_PBH_castM_inv__e128008b87d6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:00:01.642051+00:00
-- url     : https://prove2.me/theorems/db0ae2c8-e535-5315-af5a-cb73fc6aec3a
-- title:
--   P2 M Formalism Fourier Decay Alt P PBH cast M inv  e128008b87d6: P2 M Formalism Fourier Decay Alt P PBH cast M inv  e128008b87d6
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBH cast M inv  e128008b87d6 construction uses the P2 M Formalism Fourier Decay Alt P PBH cast M inv  e128008b87d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UwClosedSubgroup.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UwClosedSubgroup.lean#L21-L23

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

theorem P2M_Formalism_FourierDecayAlt_P_PBH_castM_inv__e128008b87d6 {a b : ℕ} (h : a = b) (g : B.Mat k a) : D.castM h g⁻¹ = (D.castM h g)⁻¹ := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBH».«castM_inv'» := P2M_Formalism_FourierDecayAlt_P_PBH_castM_inv__e128008b87d6
