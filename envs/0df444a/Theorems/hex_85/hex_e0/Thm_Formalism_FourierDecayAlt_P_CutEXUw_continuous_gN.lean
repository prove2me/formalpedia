-- Prove2me | Theorems.hex_85.hex_e0.Thm_Formalism_FourierDecayAlt_P_CutEXUw_continuous_gN
-- name    : Formalism.FourierDecayAlt.P.CutEXUw.continuous_gN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:44:23.863536+00:00
-- url     : https://prove2.me/theorems/85e029c6-06da-5ef4-8246-15077a72472d
-- title:
--   Cut EXUw: continuous g N
-- statement:
--   The Cut EXUw construction uses the continuous g N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEX_UwTop.lean#L143-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEX_UwTop.lean#L143-L145

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Definitions.hex_dc.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX_UwTop
import Theorems.hex_68.hex_3b.Thm_Formalism_FourierDecayAlt_P_Ux10_continuous_gN
import Theorems.hex_26.hex_ff.Thm_Formalism_FourierDecayAlt_P_Ux1_continuous_gN
import Theorems.hex_7f.hex_b9.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_continuous_gN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXUw
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutEXUw.continuous_gN {k r : ℕ} : Continuous (fun g : B.Mat k r => B.gN g) := by sorry
