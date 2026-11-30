-- Prove2me | Theorems.hex_6d.hex_4e.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_Yv
-- name    : Formalism.FourierDecayAlt.P.PBI.Sm.cd_Yv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:13:43.509202+00:00
-- url     : https://prove2.me/theorems/6d4ef97e-82b0-5e9b-b91b-2b90159909e4
-- title:
--   Sm: cd Yv
-- statement:
--   The Sm construction uses the cd Yv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L291-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L291-L303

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

theorem Formalism.FourierDecayAlt.P.PBI.Sm.cd_Yv {k : ℕ} (z' ν' : Fin (2 * r + k + 1) → ℂ) (i : (Fin r ⊕ Fin r) ⊕ Fin 2)
    (l : Fin (2 * r + k + 1)) :
    ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => Yv z' ν' T T' (Matrix.of Z) i l) Z0 := by sorry
