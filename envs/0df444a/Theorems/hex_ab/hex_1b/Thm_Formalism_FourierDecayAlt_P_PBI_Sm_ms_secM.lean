-- Prove2me | Theorems.hex_ab.hex_1b.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_secM
-- name    : Formalism.FourierDecayAlt.P.PBI.Sm.ms_secM
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:14:27.053627+00:00
-- url     : https://prove2.me/theorems/ab1b3d89-1d0d-5b0d-b53f-25583b6bf54e
-- title:
--   Sm: ms sec M
-- statement:
--   The Sm construction uses the ms sec M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L305-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L305-L312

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
variable {r : ℕ} (T T' : ℝ) (Z0 : G.Mat (r + 1)) (hT : 0 < T) (hT' : 0 < T')
  (hU : 0 < gPoly (T * T') (Matrix.of Z0))
include hT hT' hU

theorem Formalism.FourierDecayAlt.P.PBI.Sm.ms_secM {k : ℕ} (z' ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r) :
    MS (fun Z : G.Mat (r + 1) => secM z' ν' m₀ T T' (Matrix.of Z)) Z0 := by sorry
