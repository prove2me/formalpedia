-- Prove2me | Theorems.hex_8d.hex_e4.Thm_Formalism_L2_Pj_barE_eq_star
-- name    : Formalism.L2.Pj.barE_eq_star
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:14:14.288852+00:00
-- url     : https://prove2.me/theorems/8de475a6-d456-5aea-916b-289b793a1ffc
-- title:
--   Pj: bar E eq star
-- statement:
--   The Pj construction uses the bar E eq star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HalfOneAddSqrtNegIsIntegral.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HalfOneAddSqrtNegIsIntegral.lean#L77-L78

import Mathlib
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions
open scoped Pointwise

theorem Formalism.L2.Pj.barE_eq_star (D : D7) (a : 𝓞 D.host.E) :
    ((barE D a : 𝓞 D.host.E) : D.host.E) = (letI := D.host.cmStar; star (a : D.host.E)) := by sorry
