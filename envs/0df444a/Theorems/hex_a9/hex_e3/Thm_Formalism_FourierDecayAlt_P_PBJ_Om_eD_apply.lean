-- Prove2me | Theorems.hex_a9.hex_e3.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_eD_apply
-- name    : Formalism.FourierDecayAlt.P.PBJ.Om.eD_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:18:07.431788+00:00
-- url     : https://prove2.me/theorems/a9e3f297-a4e3-5e76-9d3d-4c8a5d96f131
-- title:
--   Om: e D apply
-- statement:
--   The Om construction uses the e D apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L248-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixOneZero.lean#L248-L249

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

theorem Formalism.FourierDecayAlt.P.PBJ.Om.eD_apply (n : ℕ) (q : ((Fin 1 → Fin n → ℂ) × (Fin n → Fin 1 → ℂ)) × (G.UT n → ℂ)) :
    eD n q = (q.1.1 0, q.2, G.upper q.2 *ᵥ fun i => q.1.2 i 0) := by sorry
