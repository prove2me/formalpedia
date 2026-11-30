-- Prove2me | Theorems.hex_87.hex_1d.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_gram_diag
-- name    : Formalism.FourierDecayAlt.P.OneLevelCoefficients.gram_diag
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:20:20.850045+00:00
-- url     : https://prove2.me/theorems/871db736-fa57-497c-bfae-42c2c93687ec
-- title:
--   One Level Coefficients: gram diag
-- statement:
--   The One Level Coefficients construction uses the gram diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneLevelCoefficients.lean#L230-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneLevelCoefficients.lean#L230-L235

import Definitions.hex_31.hex_97.Def_Formalism_HermitianCurvature_StatementTB
import Definitions.hex_24.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.OneLevelCoefficients
open Formalism.FourierDecayAlt.TB Finset
open scoped ComplexOrder
variable {E W : Type} [Field E]

theorem Formalism.FourierDecayAlt.P.OneLevelCoefficients.gram_diag (D : Data E W) (hG : D.GramPSD) (ε : ℝ) (hε : 0 < ε) (i : ℕ) (w : W) (p : Pt E) :
    0 ≤ (D.gram ε i w p p).re := by sorry
