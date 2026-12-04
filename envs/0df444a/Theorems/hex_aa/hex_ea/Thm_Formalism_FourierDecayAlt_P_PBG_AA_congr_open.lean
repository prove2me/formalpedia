-- Prove2me | Theorems.hex_aa.hex_ea.Thm_Formalism_FourierDecayAlt_P_PBG_AA_congr_open
-- name    : Formalism.FourierDecayAlt.P.PBG.AA_congr_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:38:07.796988+00:00
-- url     : https://prove2.me/theorems/aaea428f-2b76-5689-9592-7049c7dba0c6
-- title:
--   PBG: AA congr open
-- statement:
--   The PBG construction uses the AA congr open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightAverageSmoothComm.lean#L34-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightAverageSmoothComm.lean#L34-L54

import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_9d.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegLiftOfParts
import Definitions.hex_4c.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightAverageSmoothComm
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B4 Formalism.FourierDecayAlt.P.ChartIntegralLocal Formalism.FourierDecayAlt.P.SmoothnessOnGoodSet
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.PBG.AA_congr_open {U : Set (Mat k r)} (hU : IsOpen U) {f₁ f₂ : Mat k r → E}
    (h : ∀ x ∈ U, x ∈ GV k r → f₁ x = f₂ x) (m : ℕ) (hm : m ≤ r) (u ell : ℂ) {x : Mat k r} (hx : x ∈ U)
    (hxG : x ∈ GV k r) :
    C3.AAop k r m hm u f₁ x = C3.AAop k r m hm u f₂ x ∧ C3.AAvop k r m hm ell f₁ x = C3.AAvop k r m hm ell f₂ x := by sorry
