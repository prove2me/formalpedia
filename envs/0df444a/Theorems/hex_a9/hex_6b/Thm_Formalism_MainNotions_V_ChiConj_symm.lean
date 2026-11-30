-- Prove2me | Theorems.hex_a9.hex_6b.Thm_Formalism_MainNotions_V_ChiConj_symm
-- name    : Formalism.MainNotions.V.ChiConj.symm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:19:39.72362+00:00
-- url     : https://prove2.me/theorems/a96bb79a-608d-5091-900e-2bf2c902b29b
-- title:
--   Chi Conj: symm
-- statement:
--   The Chi Conj construction uses the symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/UnitaryThreeIrreduciblePoints.lean#L65-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/UnitaryThreeIrreduciblePoints.lean#L65-L77

import Definitions.hex_78.hex_72.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_InstLocalRingSymplecticCoefficients
import Definitions.hex_1e.hex_5c.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeIrreduciblePoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TV
open Formalism Formalism.MainNotions Formalism.MainNotions.V
variable {D : D7} (V : VData D)

theorem Formalism.MainNotions.V.ChiConj.symm (D : D7) {χ χ'' : Chi D} (h : ChiConj D χ χ'') : ChiConj D χ'' χ := by sorry
