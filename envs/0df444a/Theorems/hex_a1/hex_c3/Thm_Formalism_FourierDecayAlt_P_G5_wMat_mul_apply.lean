-- Prove2me | Theorems.hex_a1.hex_c3.Thm_Formalism_FourierDecayAlt_P_G5_wMat_mul_apply
-- name    : Formalism.FourierDecayAlt.P.G5.wMat_mul_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T21:55:15.629276+00:00
-- url     : https://prove2.me/theorems/a1c36c44-7df2-4eb0-bbd4-4eb8b144f3ed
-- title:
--   G5: w Mat mul apply
-- statement:
--   The G5 construction uses the w Mat mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContinuousInvUpper.lean#L378-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContinuousInvUpper.lean#L378-L380

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.G5
open Formalism.FourierDecayAlt.G

theorem Formalism.FourierDecayAlt.P.G5.wMat_mul_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (wMat n * A) i j = A i.rev j := by sorry
