-- Prove2me | Theorems.hex_63.hex_6d.Thm_Formalism_L2_LinkedFamiliesFixedSide_c2s
-- name    : Formalism.L2.LinkedFamiliesFixedSide.c2s
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:59:00.320136+00:00
-- url     : https://prove2.me/theorems/636d5946-6897-5537-90a6-aff25b535e72
-- title:
--   Linked Families Fixed Side: c2s
-- statement:
--   The Linked Families Fixed Side construction uses the c2s property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ClassSR.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ClassSR.lean#L16-L16

import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_6e.hex_cf.Def_Formalism_LocalToGlobal_ClassSR
import Theorems.hex_77.hex_2a.Thm_Formalism_L2_LinkedFamiliesAligned_c2s
import Theorems.hex_83.hex_ef.Thm_Formalism_L2_LinkedFamiliesKernelFrame_c2s
import Theorems.hex_42.hex_54.Thm_Formalism_L2_LinkedFamiliesOneLevel_c2s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.L2

theorem Formalism.L2.LinkedFamiliesFixedSide.c2s {eps : ℝ} {Fm : FamP eps} (h : LinkedFamiliesFixedSide Fm) : LinkedFamiliesLevelClass Fm := by sorry
