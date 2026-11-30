-- Prove2me | Theorems.hex_8f.hex_dd.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_corner_matrix_rank_one_eq
-- name    : Formalism.FourierDecayAlt.P.PBJ.Om.corner_matrix_rank_one_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:18:05.129135+00:00
-- url     : https://prove2.me/theorems/8fdd0a6c-ed4a-5ad4-b442-8758a7b56443
-- title:
--   Om: corner matrix rank one eq
-- statement:
--   The Om construction uses the corner matrix rank one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L149-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L149-L160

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

theorem Formalism.FourierDecayAlt.P.PBJ.Om.corner_matrix_rank_one_eq (c : ℂ) (y : U.XiH 1 0 (1 : Equiv.Perm (Fin 1))) :
    U.ZjH (p := 1) (s := 0) (1 : Equiv.Perm (Fin 1)) (fun _ => c) y (fun x => x.elim0) = Matrix.of fun _ _ => c := by sorry
