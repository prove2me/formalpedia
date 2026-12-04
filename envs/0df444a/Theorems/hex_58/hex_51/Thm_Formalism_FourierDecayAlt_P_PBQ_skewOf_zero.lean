-- Prove2me | Theorems.hex_58.hex_51.Thm_Formalism_FourierDecayAlt_P_PBQ_skewOf_zero
-- name    : Formalism.FourierDecayAlt.P.PBQ.skewOf_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:40:04.434806+00:00
-- url     : https://prove2.me/theorems/58517a16-eb6b-5368-90ee-161cea2c27dd
-- title:
--   PBQ: skew Of zero
-- statement:
--   The PBQ construction uses the skew Of zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RulesOnPbT.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RulesOnPbT.lean#L81-L83

import Definitions.hex_bf.hex_3d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDomP
import Definitions.hex_c2.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UwClosedSubgroup
import Definitions.hex_8b.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RulesOnPbT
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBQ.skewOf_zero {j : ℕ} : U.skewOf (0 : (G.UT j → ℂ) × (Fin j → ℝ)) = 0 := by sorry
