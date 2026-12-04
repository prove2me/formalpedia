-- Prove2me | Theorems.hex_7c.hex_80.Thm_Formalism_FourierDecayAlt_P_PBP_hasFDerivAt_base_point
-- name    : Formalism.FourierDecayAlt.P.PBP.hasFDerivAt_base_point
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:34:57.018156+00:00
-- url     : https://prove2.me/theorems/7c803e68-1421-5c6c-b9e1-45e8450fc4fa
-- title:
--   PBP: has FDeriv At base point
-- statement:
--   The PBP construction uses the has FDeriv At base point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BasePointInChart.lean#L143-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BasePointInChart.lean#L143-L152

import Definitions.hex_97.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadPictureEmptyWord
import Definitions.hex_f7.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointInChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.PBP.hasFDerivAt_base_point {n ρ : ℕ} (hn : 1 + ρ = n) (c : Fin ρ → ℂ) (τ : ℂ) :
    HasFDerivAt (pt0 hn c) (Lz (n := n)) τ := by sorry
