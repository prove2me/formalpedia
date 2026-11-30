-- Prove2me | Theorems.hex_7b.hex_e9.Thm_P2M_Formalism_BasicNotions_SizeData__aT_le__0d4e8a9cebce
-- name    : P2M_Formalism_BasicNotions_SizeData__aT_le__0d4e8a9cebce
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:43:05.78002+00:00
-- url     : https://prove2.me/theorems/7be9a1c1-63f4-4755-928d-7e2f9513a4c3
-- title:
--   P2 M Formalism Basic Notions Size Data  a T le  0d4e8a9cebce: P2 M Formalism Basic Notions Size Data  a T le  0d4e8a9cebce
-- statement:
--   The P2 M Formalism Basic Notions Size Data  a T le  0d4e8a9cebce construction uses the P2 M Formalism Basic Notions Size Data  a T le  0d4e8a9cebce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L106-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L106-L113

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

theorem P2M_Formalism_BasicNotions_SizeData__aT_le__0d4e8a9cebce {D : D7} (L : SizeData₂ D) (t : D.host.TT) : (L.aT t : ℝ) ≤ 6 / 5 * L.sc.a := by sorry

alias «Formalism».«BasicNotions».«SizeData₂».«aT_le'» := P2M_Formalism_BasicNotions_SizeData__aT_le__0d4e8a9cebce
