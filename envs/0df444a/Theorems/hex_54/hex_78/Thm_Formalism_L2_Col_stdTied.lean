-- Prove2me | Theorems.hex_54.hex_78.Thm_Formalism_L2_Col_stdTied
-- name    : Formalism.L2.Col.stdTied
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T00:04:49.385669+00:00
-- url     : https://prove2.me/theorems/5478899b-81a1-5ddd-b306-8ee0b0b79cb3
-- title:
--   Col: std Tied
-- statement:
--   The Col construction uses the std Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LocalLevelIsKOneEverywhere.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/LocalLevelIsKOneEverywhere.lean#L108-L109

import Definitions.hex_c7.hex_2e.Def_Formalism_LocalToGlobal_Columns_ExistsPlaceOverFirstPrime
import Definitions.hex_e8.hex_3f.Def_Formalism_LocalToGlobal_Columns_TiedGlPl
import Definitions.hex_e2.hex_64.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneEverywhere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d)

theorem Formalism.L2.Col.stdTied (hS : SpStd d.toColBase) : CH.StdTied (d.colRec a) := by sorry
