-- Prove2me | Theorems.hex_d4.hex_ed.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_cont_ofSnd
-- name    : Formalism.FourierDecayAlt.P.WirtingerOperators.cont_ofSnd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:30:57.606524+00:00
-- url     : https://prove2.me/theorems/d4ed2222-3604-5ba8-9615-6dc3b332df01
-- title:
--   Wirtinger Operators: cont of Snd
-- statement:
--   The Wirtinger Operators construction uses the cont of Snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffOfSnd.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffOfSnd.lean#L16-L16

import Definitions.hex_46.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParamCommF
import Definitions.hex_12.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOfSnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {j : ℕ}

theorem Formalism.FourierDecayAlt.P.WirtingerOperators.cont_ofSnd : Continuous fun q : ℂ × (Fin j → Fin j → ℂ) => (Matrix.of q.2 : MJ j) := by sorry
