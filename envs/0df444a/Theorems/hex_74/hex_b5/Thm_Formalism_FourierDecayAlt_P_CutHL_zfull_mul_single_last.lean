-- Prove2me | Theorems.hex_74.hex_b5.Thm_Formalism_FourierDecayAlt_P_CutHL_zfull_mul_single_last
-- name    : Formalism.FourierDecayAlt.P.CutHL.zfull_mul_single_last
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:10:03.790658+00:00
-- url     : https://prove2.me/theorems/74b50b8c-fa30-5b84-ac9c-31020eb9d554
-- title:
--   Cut HL: zfull mul single last
-- statement:
--   The Cut HL construction uses the zfull mul single last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L24-L33

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_10.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {j : ℕ}

theorem Formalism.FourierDecayAlt.P.CutHL.zfull_mul_single_last (W : Matrix (Fin j) (Fin j) ℂ) (σ : ℂ) :
    zfull W σ * Matrix.single (Fin.last j) (Fin.last j) (1 : ℂ) = σ • Matrix.single (Fin.last j) (Fin.last j) (1 : ℂ) := by sorry
