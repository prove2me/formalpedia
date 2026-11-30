-- Prove2me | Theorems.hex_9a.hex_53.Thm_GlobalTheory_GH_cmData0_negTwo
-- name    : GlobalTheory.GH.cmData0_negTwo
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:30:08.039391+00:00
-- url     : https://prove2.me/theorems/9a535eef-7ac2-5003-a174-0b6e20ab77c6
-- title:
--   GH: cm Data0 neg Two
-- statement:
--   The GH construction uses the cm Data0 neg Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/IsRationalUnitaryDeterminantMap.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/IsRationalUnitaryDeterminantMap.lean#L27-L28

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_e8.hex_58.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_CcKPrimitive
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IsRationalUnitaryDeterminantMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.GH

theorem GlobalTheory.GH.cmData0_negTwo : CMData0 ℚ negTwoConj (fun w : InfinitePlace NegTwoField => w.embedding) := by sorry
