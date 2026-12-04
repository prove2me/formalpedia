-- Prove2me | Theorems.hex_7f.hex_86.Thm_Formalism_FourierDecayAlt_P_CutHLMZ_AAvop_zero
-- name    : Formalism.FourierDecayAlt.P.CutHLMZ.AAvop_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:47:01.005878+00:00
-- url     : https://prove2.me/theorems/7f8642a6-26c8-5750-bd93-428e2b7b18af
-- title:
--   Cut HLMZ: AAvop zero
-- statement:
--   The Cut HLMZ construction uses the AAvop zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLMinusZeroOfParts.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLMinusZeroOfParts.lean#L25-L27

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_49.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLMinusZeroOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHLMZ
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.CutHL
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutHLMZ.AAvop_zero (h : 0 ≤ r) (ell : ℂ) (f : Q.Mx k r → E) (g : Q.Mx k r) : C3.AAvop k r 0 h ell f g = f g := by sorry
