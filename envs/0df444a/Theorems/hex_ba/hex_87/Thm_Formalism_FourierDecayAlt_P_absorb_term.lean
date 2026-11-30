-- Prove2me | Theorems.hex_ba.hex_87.Thm_Formalism_FourierDecayAlt_P_absorb_term
-- name    : Formalism.FourierDecayAlt.P.absorb_term
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:27:26.055225+00:00
-- url     : https://prove2.me/theorems/ba87310d-0096-5c24-87f5-35a910aa31eb
-- title:
--   P: absorb term
-- statement:
--   The P construction uses the absorb term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EnergyEstimateFromParts.lean#L86-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EnergyEstimateFromParts.lean#L86-L86

import Definitions.hex_67.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightedL2ConstMul
import Definitions.hex_61.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cauchy
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.absorb_term : Formalism.FourierDecayAlt.LE.Absorb := by sorry
