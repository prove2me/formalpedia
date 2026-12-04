-- Prove2me | Theorems.hex_8f.hex_b0.Thm_Formalism_L2_Col_prime_fourteen_billion_example
-- name    : Formalism.L2.Col.prime_fourteen_billion_example
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:58:03.634724+00:00
-- url     : https://prove2.me/theorems/8fb08f35-a2d9-5de9-a4f1-c6c0cf790942
-- title:
--   Col: prime fourteen billion example
-- statement:
--   The Col construction uses the prime fourteen billion example property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColFormsInst.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColFormsInst.lean#L26-L26

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ 1 ≤ LL)
set_option maxRecDepth 1000000

theorem Formalism.L2.Col.prime_fourteen_billion_example : Nat.Prime 14145788201 := by sorry
