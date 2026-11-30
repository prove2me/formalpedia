-- Prove2me | Theorems.hex_d3.hex_f3.Thm_Formalism_L2_DIV_lvlOpSpec_of
-- name    : Formalism.L2.DIV.lvlOpSpec_of
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:49:37.819012+00:00
-- url     : https://prove2.me/theorems/d3f378b5-c5cb-47db-b7c3-d22556a82cb6
-- title:
--   DIV: lvl Op Spec of
-- statement:
--   The DIV construction uses the lvl Op Spec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ProjLemmas.lean#L1087-L1114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ProjLemmas.lean#L1087-L1114

import Mathlib
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_e7.hex_1f.Def_Formalism_LocalToGlobal_Divisibility_ClassSumLemmas
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues

theorem Formalism.L2.DIV.lvlOpSpec_of (h1 : CutOrthProj) (h2 : LvlIdemSpec) : LvlOpSpec := by sorry
