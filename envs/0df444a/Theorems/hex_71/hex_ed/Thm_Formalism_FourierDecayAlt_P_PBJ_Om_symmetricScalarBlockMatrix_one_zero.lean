-- Prove2me | Theorems.hex_71.hex_ed.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_symmetricScalarBlockMatrix_one_zero
-- name    : Formalism.FourierDecayAlt.P.PBJ.Om.symmetricScalarBlockMatrix_one_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:16:57.723128+00:00
-- url     : https://prove2.me/theorems/71ededdd-043c-5ad8-9fc8-592a35987f4a
-- title:
--   Om: symmetric Scalar Block Matrix one zero
-- statement:
--   The Om construction uses the symmetric Scalar Block Matrix one zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L95-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L95-L103

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Om

theorem Formalism.FourierDecayAlt.P.PBJ.Om.symmetricScalarBlockMatrix_one_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin 1) ℂ) (C : Matrix (Fin 1) (Fin n) ℂ)
    (D : Matrix (Fin 1) (Fin 1) ℂ) : U.blk2 A B C D = G.blk A (fun i => B i 0) (fun j => C 0 j) (D 0 0) := by sorry
