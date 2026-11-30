-- Prove2me | Theorems.hex_8c.hex_c6.Thm_BaseChangeColon_intNumL_cons
-- name    : BaseChangeColon.intNumL_cons
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:39:58.220501+00:00
-- url     : https://prove2.me/theorems/8cc6f96f-6d09-5b80-8a6a-e7a7c6f7b073
-- title:
--   Base Change Colon: int Num L cons
-- statement:
--   The Base Change Colon construction uses the int Num L cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/IntNumLCons.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/IntNumLCons.lean#L7-L12

import Mathlib
import Definitions.hex_4d.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BundleObjects
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_f2.hex_80.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLCons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR

theorem BaseChangeColon.intNumL_cons (F : Type) [Field F] (K : Type) [DecidableEq K] (ι : K → Type)
    (V : Ideal (MRing ι F)) (b : K → ℤ) (l : List (K → ℤ)) :
    intNumL F V (b :: l) = intNum F V (Matrix.vecCons b l.get) := by sorry
