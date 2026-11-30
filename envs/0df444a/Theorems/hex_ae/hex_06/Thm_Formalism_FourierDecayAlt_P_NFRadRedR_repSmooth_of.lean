-- Prove2me | Theorems.hex_ae.hex_06.Thm_Formalism_FourierDecayAlt_P_NFRadRedR_repSmooth_of
-- name    : Formalism.FourierDecayAlt.P.NFRadRedR.repSmooth_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:47:16.257605+00:00
-- url     : https://prove2.me/theorems/ae067098-c114-5b94-a91b-fd8b3eb44869
-- title:
--   NFRad Red R: rep Smooth of
-- statement:
--   The NFRad Red R construction uses the rep Smooth of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NFRadRedR.lean#L125-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NFRadRedR.lean#L125-L168

import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_8a.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRadRedR
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.NFRadRedR.repSmooth_of (hLL : LocLog) : NFRadRedS.RepSmooth := by sorry
