-- Prove2me | Theorems.hex_48.hex_ec.Thm_Formalism_L2_Ker_Cd_Inhab_stdL_isSD
-- name    : Formalism.L2.Ker.Cd.Inhab.stdL_isSD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:21:00.565562+00:00
-- url     : https://prove2.me/theorems/48ec0fd7-4e2e-595e-9e41-55a4160fd118
-- title:
--   Inhab: std L is SD
-- statement:
--   The Inhab construction uses the std L is SD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/StdLat.lean#L34-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/StdLat.lean#L34-L80

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_12.hex_46.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.Inhab
open Formalism.BasicNotions NumberField
variable (D : Car)

theorem Formalism.L2.Ker.Cd.Inhab.stdL_isSD (N : ℕ) : (letI := D.host.cmStar; IsSDLat D.host.E N (Formalism.L2.Ker.Cd.StandardLatticesGL3.stdL D N)) := by sorry
