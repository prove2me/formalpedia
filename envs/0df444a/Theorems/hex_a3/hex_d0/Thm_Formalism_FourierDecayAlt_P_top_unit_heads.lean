-- Prove2me | Theorems.hex_a3.hex_d0.Thm_Formalism_FourierDecayAlt_P_top_unit_heads
-- name    : Formalism.FourierDecayAlt.P.top_unit_heads
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T11:37:39.754104+00:00
-- url     : https://prove2.me/theorems/a3d03064-f0c0-5bc7-9fa0-83c1c5cbdbb1
-- title:
--   P: top unit heads
-- statement:
--   The P construction uses the top unit heads property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PullLatticeTypedUnit.lean#L149-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PullLatticeTypedUnit.lean#L149-L183

import Definitions.hex_c7.hex_19.Def_Formalism_HermitianCurvature_StatementJ
import Definitions.hex_1c.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OutsideSystemsBound
import Definitions.hex_99.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AxiomsFromFamilies
import Definitions.hex_52.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevToThreshold
import Definitions.hex_92.hex_34.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PullLatticeTypedUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.J
open scoped ComplexConjugate ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Classical

theorem Formalism.FourierDecayAlt.P.top_unit_heads : Formalism.FourierDecayAlt.J.TopUnitHeads := by sorry
