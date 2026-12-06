-- Prove2me | Theorems.hex_70.hex_20.Thm_Formalism_FourierDecayAlt_P_PBASM_builtBounds2CptOfLeaves
-- name    : Formalism.FourierDecayAlt.P.PBASM.builtBounds2CptOfLeaves
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:37:19.25868+00:00
-- url     : https://prove2.me/theorems/70206d51-b346-5395-9476-d51652e53c8a
-- title:
--   PBASM: built Bounds2 Cpt Of Leaves
-- statement:
--   The PBASM construction uses the built Bounds2 Cpt Of Leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BuiltBoundsCompactOfLeaves.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BuiltBoundsCompactOfLeaves.lean#L45-L51

import Definitions.hex_75.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThresholdsPositive
import Definitions.hex_ea.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocBOf
import Definitions.hex_fe.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositivityBoundOfActual
import Definitions.hex_d0.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralBoundOfParts
import Definitions.hex_0d.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocalPositiveCompactSupport
import Definitions.hex_3e.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftLocalPositiveCompactSupport
import Definitions.hex_8c.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBASM
open Formalism.FourierDecayAlt NumberField

theorem Formalism.FourierDecayAlt.P.PBASM.builtBounds2CptOfLeaves : BuiltBounds2CptOfLeaves := by sorry
