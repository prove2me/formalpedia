-- Prove2me | Theorems.hex_a0.hex_8e.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_omLong_eq
-- name    : Formalism.FourierDecayAlt.P.PBJ.Om.omLong_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:17:06.10033+00:00
-- url     : https://prove2.me/theorems/a08e88ca-28fe-5449-b64d-3415ba0f8a38
-- title:
--   Om: om Long eq
-- statement:
--   The Om construction uses the om Long eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L61-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L61-L87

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

theorem Formalism.FourierDecayAlt.P.PBJ.Om.omLong_eq (β : ℂ) (n : ℕ) (z : ℂ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Φ : G.Mat (n + 1) → V) :
    G.OmLong β n Φ z = (((Real.toNNReal (‖β‖ / (2 * Real.pi)) ^ Fintype.card (G.UT (n + 1)) : NNReal) : ℝ) : ℂ) •
      U.PhiTop (p := n + 1) (s := 0) β (Fin.revPerm : Equiv.Perm (Fin (n + 1))) (fun _ => z) Φ
        (fun x => x.elim0) := by sorry
