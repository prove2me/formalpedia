-- Prove2me | Theorems.hex_99.hex_25.Thm_Formalism_FourierDecayAlt_P_CutHL_zfull_sub
-- name    : Formalism.FourierDecayAlt.P.CutHL.zfull_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:17:25.280493+00:00
-- url     : https://prove2.me/theorems/9925c28a-2a5f-5394-87ad-fee8ce1b4f49
-- title:
--   Cut HL: zfull sub
-- statement:
--   The Cut HL construction uses the zfull sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L16-L22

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

theorem Formalism.FourierDecayAlt.P.CutHL.zfull_sub (W : Matrix (Fin j) (Fin j) ℂ) (σ τ : ℂ) :
    zfull W σ = zfull W τ + (σ - τ) • Matrix.single (Fin.last j) (Fin.last j) (1 : ℂ) := by sorry
