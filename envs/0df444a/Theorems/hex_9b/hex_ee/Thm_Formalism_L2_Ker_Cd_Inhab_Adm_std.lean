-- Prove2me | Theorems.hex_9b.hex_ee.Thm_Formalism_L2_Ker_Cd_Inhab_Adm_std
-- name    : Formalism.L2.Ker.Cd.Inhab.Adm_std
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:21:28.568788+00:00
-- url     : https://prove2.me/theorems/9beee600-e037-510f-b92b-7ecf8ffe94fd
-- title:
--   Inhab: Adm std
-- statement:
--   The Inhab construction uses the Adm std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/StdLat.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/StdLat.lean#L82-L84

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

theorem Formalism.L2.Ker.Cd.Inhab.Adm_std (N N' : ℕ) (h : Even N) (h' : Even N') :
    Formalism.L2.Ker.Cd.TaylorLogMetric.admitted D N N' (Formalism.L2.Ker.Cd.StandardLatticesGL3.stdL D N) (Formalism.L2.Ker.Cd.StandardLatticesGL3.stdL D N') := by sorry
