-- Prove2me | Theorems.hex_5a.hex_9d.Thm_Formalism_FourierDecayAlt_P_CutHLPZ_AAop_zero
-- name    : Formalism.FourierDecayAlt.P.CutHLPZ.AAop_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:46:58.731526+00:00
-- url     : https://prove2.me/theorems/5a9d73e6-b119-5ee1-bddc-9d6572f0accd
-- title:
--   Cut HLPZ: AAop zero
-- statement:
--   The Cut HLPZ construction uses the AAop zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLPlusZeroOfParts.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLPlusZeroOfParts.lean#L25-L27

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_f8.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLPlusZeroOfParts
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHLPZ
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.CutHL
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutHLPZ.AAop_zero (h : 0 ≤ r) (u : ℂ) (f : Q.Mx k r → E) (g : Q.Mx k r) : C3.AAop k r 0 h u f g = f g := by sorry
