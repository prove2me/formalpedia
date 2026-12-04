-- Prove2me | Theorems.hex_82.hex_e7.Thm_Formalism_FourierDecayAlt_P_CutHL_hM_inLie
-- name    : Formalism.FourierDecayAlt.P.CutHL.hM_inLie
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:18:59.674153+00:00
-- url     : https://prove2.me/theorems/82e78ff8-54ce-5f5c-b3c0-4c845b5d0438
-- title:
--   Cut HL: h M in Lie
-- statement:
--   The Cut HL construction uses the h M in Lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L114-L115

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r j : ℕ}

theorem Formalism.FourierDecayAlt.P.CutHL.hM_inLie (hj : j + 1 ≤ r) (s : ℂ) : Q.inLieLev k r 0 (hM k r j hj (Fin.last j) (Fin.last j) s) := by sorry
