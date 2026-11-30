-- Prove2me | Theorems.hex_81.hex_fa.Thm_Formalism_FourierDecayAlt_P_NFRadRedL_add_one_mul_cinv
-- name    : Formalism.FourierDecayAlt.P.NFRadRedL.add_one_mul_cinv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:47:12.83867+00:00
-- url     : https://prove2.me/theorems/81fa9549-3851-5fc6-a137-78554116cc5e
-- title:
--   NFRad Red L: add one mul cinv
-- statement:
--   The NFRad Red L construction uses the add one mul cinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NFRadRedL.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NFRadRedL.lean#L18-L19

import Definitions.hex_8a.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedR
import Definitions.hex_0e.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRadRedL
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.NFRadRedL.add_one_mul_cinv {g : Q.Mx k r} (hg : IsUnit (g + 1).det) : (g + 1) * cinv g = g - 1 := by sorry
