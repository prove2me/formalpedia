-- Prove2me | Theorems.hex_53.hex_36.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_det_ne_of_gPoly
-- name    : Formalism.FourierDecayAlt.P.PBI.Sm.det_ne_of_gPoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:02:30.412381+00:00
-- url     : https://prove2.me/theorems/53362978-620d-5f01-b5eb-95e1bce7db92
-- title:
--   Sm: det ne of g Poly
-- statement:
--   The Sm construction uses the det ne of g Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L97-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L97-L104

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

theorem Formalism.FourierDecayAlt.P.PBI.Sm.det_ne_of_gPoly (hT : 0 < T) (hT' : 0 < T') {M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (hU : 0 < gPoly (T * T') M) : M.det ≠ 0 := by sorry
