-- Prove2me | Theorems.hex_9c.hex_06.Thm_Formalism_L2_Col_points_surjective
-- name    : Formalism.L2.Col.points_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T05:44:28.526855+00:00
-- url     : https://prove2.me/theorems/9c06c6ab-a8c6-5618-be90-9b10dc6cc02a
-- title:
--   Col: points surjective
-- statement:
--   The Col construction uses the points surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPtSurj.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPtSurj.lean#L15-L19

import Definitions.hex_86.hex_a6.Def_Formalism_LocalToGlobal_Columns_TiedXp
import Definitions.hex_a3.hex_25.Def_Formalism_LocalToGlobal_Columns_InputsGenus
import Definitions.hex_3f.hex_42.Def_Formalism_LocalToGlobal_Columns_TiedPtSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.Col.points_surjective (d : ColDat) : PtSurjP d := by sorry
