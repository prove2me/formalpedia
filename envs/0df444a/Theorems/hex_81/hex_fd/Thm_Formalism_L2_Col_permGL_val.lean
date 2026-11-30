-- Prove2me | Theorems.hex_81.hex_fd.Thm_Formalism_L2_Col_permGL_val
-- name    : Formalism.L2.Col.permGL_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:34:37.58204+00:00
-- url     : https://prove2.me/theorems/81fd7588-511c-477b-8bf3-cb023ba31da4
-- title:
--   Col: perm GL val
-- statement:
--   The Col construction uses the perm GL val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZp.lean#L42-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZp.lean#L42-L42

import Mathlib
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Col
open Matrix
variable (R : Type) [CommRing R] {n : ℕ}

theorem Formalism.L2.Col.permGL_val (s : Equiv.Perm (Fin n)) : ((permGL R s : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = pM R s := by sorry
