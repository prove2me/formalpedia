-- Prove2me | Theorems.hex_83.hex_48.Thm_P2M_Formalism_BasicNotions_D7_X__posDef_0de340c5ce0c
-- name    : P2M_Formalism_BasicNotions_D7_X__posDef_0de340c5ce0c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:30:21.143213+00:00
-- url     : https://prove2.me/theorems/8348ff85-dc19-44e7-bb0e-3ec72860e968
-- title:
--   P2 M Formalism Basic Notions D7 X  pos Def 0de340c5ce0c: P2 M Formalism Basic Notions D7 X  pos Def 0de340c5ce0c
-- statement:
--   The P2 M Formalism Basic Notions D7 X  pos Def 0de340c5ce0c construction uses the P2 M Formalism Basic Notions D7 X  pos Def 0de340c5ce0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/PosOfIsomEmb.lean#L176-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/PosOfIsomEmb.lean#L176-L177

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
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
open NumberField
open Formalism.BasicNotions.D7
variable (D : D7)

theorem P2M_Formalism_BasicNotions_D7_X__posDef_0de340c5ce0c : letI := D.host.cmStar; D.sp.X'.IsPosDef := by sorry

alias «Formalism».«BasicNotions».«D7».«X'_posDef» := P2M_Formalism_BasicNotions_D7_X__posDef_0de340c5ce0c
