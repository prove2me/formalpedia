-- Prove2me | Theorems.hex_4d.hex_50.Thm_Formalism_FourierDecayAlt_P_CutHL_zfull_mul_single_rev
-- name    : Formalism.FourierDecayAlt.P.CutHL.zfull_mul_single_rev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:10:11.060612+00:00
-- url     : https://prove2.me/theorems/4d50f585-5da0-5a6e-b0b1-9bd2ba532bf3
-- title:
--   Cut HL: zfull mul single rev
-- statement:
--   The Cut HL construction uses the zfull mul single rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L46-L49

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

theorem Formalism.FourierDecayAlt.P.CutHL.zfull_mul_single_rev (W : Matrix (Fin j) (Fin j) ℂ) (σ : ℂ) :
    zfull W σ * Matrix.single (Fin.last j) (Fin.last j).rev (1 : ℂ) =
      σ • Matrix.single (Fin.last j) (Fin.last j).rev (1 : ℂ) := by sorry
