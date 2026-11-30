-- Prove2me | Theorems.hex_cb.hex_91.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_adj
-- name    : Formalism.FourierDecayAlt.P.PBI.Sm.ms_adj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:07:02.669942+00:00
-- url     : https://prove2.me/theorems/cb913fcd-4804-48da-b401-0594a82e23b5
-- title:
--   Sm: ms adj
-- statement:
--   The Sm construction uses the ms adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L79-L81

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {m n : Type*} [Fintype m] [Fintype n]
variable [DecidableEq m]

theorem Formalism.FourierDecayAlt.P.PBI.Sm.ms_adj {f : E → Matrix m m ℂ} (hf : MS f x) : MS (fun y => (f y).adjugate) x := by sorry
