-- Prove2me | Theorems.hex_6e.hex_c8.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_Heta
-- name    : Formalism.FourierDecayAlt.P.PBI.Sm.cd_Heta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:57:07.678299+00:00
-- url     : https://prove2.me/theorems/6ec89e6c-9f7e-5251-97c4-45d45cc572f2
-- title:
--   Sm: cd Heta
-- statement:
--   The Sm construction uses the cd Heta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L168-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L168-L172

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
variable (Z0 : G.Mat (r + 1)) (hT : 0 < T) (hT' : 0 < T') (hU : 0 < gPoly (T * T') (Matrix.of Z0))
include hT hT' hU

theorem Formalism.FourierDecayAlt.P.PBI.Sm.cd_Heta (b c : Fin (r + 1)) :
    ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => Heta T T' (Matrix.of Z) b c) Z0 := by sorry
