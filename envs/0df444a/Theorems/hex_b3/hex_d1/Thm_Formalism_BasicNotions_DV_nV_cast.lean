-- Prove2me | Theorems.hex_b3.hex_d1.Thm_Formalism_BasicNotions_DV_nV_cast
-- name    : Formalism.BasicNotions.DV.nV_cast
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:00:51.798748+00:00
-- url     : https://prove2.me/theorems/b3d11dcd-561e-42b9-b7fe-2042c8465b70
-- title:
--   DV: n V cast
-- statement:
--   The DV construction uses the n V cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataKap.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataKap.lean#L54-L58

import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open scoped BigOperators
open Formalism.BasicNotions.DV

theorem Formalism.BasicNotions.DV.nV_cast (R : Ranks) : (R.nV : ℚ) = (R.k : ℚ) + R.m - 1 + R.t := by sorry
