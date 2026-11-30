-- Prove2me | Theorems.hex_4d.hex_91.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_of
-- name    : Formalism.FourierDecayAlt.P.PBI.Sm.ms_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:02:09.618592+00:00
-- url     : https://prove2.me/theorems/4d917c9f-21c4-58c5-b09d-6e32ef07c605
-- title:
--   Sm: ms of
-- statement:
--   The Sm construction uses the ms of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L95-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L95-L95

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {r : ℕ} (T T' : ℝ)

theorem Formalism.FourierDecayAlt.P.PBI.Sm.ms_of (Z0 : G.Mat (r + 1)) : MS (fun Z : G.Mat (r + 1) => Matrix.of Z) Z0 := by sorry
