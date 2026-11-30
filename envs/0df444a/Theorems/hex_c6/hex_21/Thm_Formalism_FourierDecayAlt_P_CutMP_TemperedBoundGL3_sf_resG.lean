-- Prove2me | Theorems.hex_c6.hex_21.Thm_Formalism_FourierDecayAlt_P_CutMP_TemperedBoundGL3_sf_resG
-- name    : Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3.sf_resG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:25:41.992219+00:00
-- url     : https://prove2.me/theorems/c6218f53-5801-5fbc-9294-36953761abe7
-- title:
--   Tempered Bound GL3: sf res G
-- statement:
--   The Tempered Bound GL3 construction uses the sf res G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ResGDifferentiableAt.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ResGDifferentiableAt.lean#L11-L22

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_82.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGDifferentiableAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3
noncomputable section
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3.sf_resG {D : Set (Mx k r)} {F : Mx k r → E} (hF : SmoothLev k r 0 D F) (i : Fin (r + 1)) :
    SmoothFam k r i (Formalism.FourierDecayAlt.P.Qx6.UU (Formalism.FourierDecayAlt.P.Qx6.Dcell D i)) (resG k r i F) := by sorry
