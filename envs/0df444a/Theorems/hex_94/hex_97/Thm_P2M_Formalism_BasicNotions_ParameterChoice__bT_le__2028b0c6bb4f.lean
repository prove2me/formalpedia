-- Prove2me | Theorems.hex_94.hex_97.Thm_P2M_Formalism_BasicNotions_ParameterChoice__bT_le__2028b0c6bb4f
-- name    : P2M_Formalism_BasicNotions_ParameterChoice__bT_le__2028b0c6bb4f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:50:39.045047+00:00
-- url     : https://prove2.me/theorems/9497f422-b965-5456-867d-e18a45d1719e
-- title:
--   P2 M Formalism Basic Notions Parameter Choice  b T le  2028b0c6bb4f: P2 M Formalism Basic Notions Parameter Choice  b T le  2028b0c6bb4f
-- statement:
--   The P2 M Formalism Basic Notions Parameter Choice  b T le  2028b0c6bb4f construction uses the P2 M Formalism Basic Notions Parameter Choice  b T le  2028b0c6bb4f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L85-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L85-L102

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.FrobeniusOrbits
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.ParameterChoice'
variable {D : D7} {L : SizeData₂ D}

theorem P2M_Formalism_BasicNotions_ParameterChoice__bT_le__2028b0c6bb4f (P : ParameterChoice' D L) (t : D.host.TT) : (L.bT t : ℝ) ≤ 5 / 4 * L.sc.b' := by sorry

alias «Formalism».«BasicNotions».«ParameterChoice'».«bT_le'» := P2M_Formalism_BasicNotions_ParameterChoice__bT_le__2028b0c6bb4f
