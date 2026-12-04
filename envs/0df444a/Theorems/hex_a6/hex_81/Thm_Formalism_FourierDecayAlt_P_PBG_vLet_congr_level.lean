-- Prove2me | Theorems.hex_a6.hex_81.Thm_Formalism_FourierDecayAlt_P_PBG_vLet_congr_level
-- name    : Formalism.FourierDecayAlt.P.PBG.vLet_congr_level
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:25:13.741746+00:00
-- url     : https://prove2.me/theorems/a681eded-2a47-57b2-9cde-0effd9642585
-- title:
--   PBG: v Let congr level
-- statement:
--   The PBG construction uses the v Let congr level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FirstDerivativeAtNormalSet.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FirstDerivativeAtNormalSet.lean#L57-L59

import Definitions.hex_6d.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothLevOfLoc
import Definitions.hex_1c.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegLiftOf
import Definitions.hex_24.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstDerivativeAtNormalSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.PBG.vLet_congr_level {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (z z' : Fin (2 * r + k + 1) → ℂ) {j₁ j₂ : ℕ} (hj : j₁ = j₂) (h₁ : j₁ ≤ r) (h₂ : j₂ ≤ r) (l : C.Letter) (e : Fin 2)
    (f : B.Mat k r → E) : D.vLet k r z z' j₁ h₁ l e f = D.vLet k r z z' j₂ h₂ l e f := by sorry
