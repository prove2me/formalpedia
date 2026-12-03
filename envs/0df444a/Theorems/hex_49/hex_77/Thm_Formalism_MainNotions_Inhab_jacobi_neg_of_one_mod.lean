-- Prove2me | Theorems.hex_49.hex_77.Thm_Formalism_MainNotions_Inhab_jacobi_neg_of_one_mod
-- name    : Formalism.MainNotions.Inhab.jacobi_neg_of_one_mod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:06:59.639224+00:00
-- url     : https://prove2.me/theorems/4977e2d5-08d5-58a3-ac4c-011cde5441fa
-- title:
--   Inhab: jacobi neg of one mod
-- statement:
--   The Inhab construction uses the jacobi neg of one mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/GenSplit.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/GenSplit.lean#L11-L22

import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_2c.hex_2c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero
import Definitions.hex_64.hex_62.Def_Formalism_SharpRestriction_InertJacobiLevels_GenSplit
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
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField

theorem Formalism.MainNotions.Inhab.jacobi_neg_of_one_mod {a g : ℕ} (ha : Odd a) (h4 : g % 4 = 1) (hg : g ≡ 1 [MOD a]) :
    jacobiSym (-(a : ℤ)) g = 1 := by sorry
