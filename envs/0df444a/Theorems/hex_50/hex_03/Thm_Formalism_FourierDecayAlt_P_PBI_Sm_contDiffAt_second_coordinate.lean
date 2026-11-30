-- Prove2me | Theorems.hex_50.hex_03.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_contDiffAt_second_coordinate
-- name    : Formalism.FourierDecayAlt.P.PBI.Sm.contDiffAt_second_coordinate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:48:40.133989+00:00
-- url     : https://prove2.me/theorems/5003cd4b-12f4-591c-a939-c350b1c0ede0
-- title:
--   Sm: cont Diff At second coordinate
-- statement:
--   The Sm construction uses the cont Diff At second coordinate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L215-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L215-L216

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {r : ℕ}

theorem Formalism.FourierDecayAlt.P.PBI.Sm.contDiffAt_second_coordinate {c : E → Co r} (hc : ContDiffAt ℝ ∞' c x) (a : Fin r) :
    ContDiffAt ℝ ∞' (fun y => (c y).2.1 a) x := by sorry
