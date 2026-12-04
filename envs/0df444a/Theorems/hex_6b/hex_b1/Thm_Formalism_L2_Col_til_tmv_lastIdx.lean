-- Prove2me | Theorems.hex_6b.hex_b1.Thm_Formalism_L2_Col_til_tmv_lastIdx
-- name    : Formalism.L2.Col.til_tmv_lastIdx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:20:57.646317+00:00
-- url     : https://prove2.me/theorems/6bb155cb-48fc-5a27-9d95-d728b1fbd3a1
-- title:
--   Col: til tmv last Idx
-- statement:
--   The Col construction uses the til tmv last Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L215-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L215-L217

import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.Col.til_tmv_lastIdx (n : ℕ) [NeZero (n + 1)] : lastIdx (n + 1) = Fin.last n := by sorry
