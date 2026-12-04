-- Prove2me | Theorems.hex_6a.hex_3f.Thm_Formalism_FourierDecayAlt_P_PBG_foldT_congr_open
-- name    : Formalism.FourierDecayAlt.P.PBG.foldT_congr_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:38:10.845618+00:00
-- url     : https://prove2.me/theorems/6a3f3ab4-006a-5f6f-910c-523dfbc351d6
-- title:
--   PBG: fold T congr open
-- statement:
--   The PBG construction uses the fold T congr open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightAverageSmoothComm.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightAverageSmoothComm.lean#L19-L32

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

theorem Formalism.FourierDecayAlt.P.PBG.foldT_congr_open {U : Set (Mat k r)} (hU : IsOpen U) :
    ∀ (ts : List (ℂ × Fin (2 * r + k + 1) × Fin (2 * r + k + 1))) {f₁ f₂ : Mat k r → E},
      (∀ x ∈ U, x ∈ GV k r → f₁ x = f₂ x) →
      ∀ x ∈ U, x ∈ GV k r → Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.foldT ts f₁ x = Formalism.FourierDecayAlt.P.CapelliWordSumExpansion.foldT ts f₂ x
  := by sorry
