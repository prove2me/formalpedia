-- Prove2me | Theorems.hex_7a.hex_9c.Thm_Formalism_MainNotions_Inhab_trivialSide_rrDef_of_subsingleton
-- name    : Formalism.MainNotions.Inhab.trivialSide_rrDef_of_subsingleton
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:00:10.531893+00:00
-- url     : https://prove2.me/theorems/7a9cd228-9170-5f43-b338-23f15522fec1
-- title:
--   Inhab: trivial Side rr Def of subsingleton
-- statement:
--   The Inhab construction uses the trivial Side rr Def of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraZero.lean#L90-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraZero.lean#L90-L90

import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_f2.hex_00.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleClassGroupCardPos
import Definitions.hex_1e.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField IsDedekindDomain

theorem Formalism.MainNotions.Inhab.trivialSide_rrDef_of_subsingleton (D : D7) [Subsingleton D.what₂.EE0] : (trivialSide D).s.RRDef := by sorry
