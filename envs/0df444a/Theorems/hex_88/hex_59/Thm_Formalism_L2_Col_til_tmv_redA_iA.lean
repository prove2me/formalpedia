-- Prove2me | Theorems.hex_88.hex_59.Thm_Formalism_L2_Col_til_tmv_redA_iA
-- name    : Formalism.L2.Col.til_tmv_redA_iA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:14:24.742195+00:00
-- url     : https://prove2.me/theorems/8859fa2b-7232-5874-b838-493b1aeb42b4
-- title:
--   Col: til tmv red A i A
-- statement:
--   The Col construction uses the til tmv red A i A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L260-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L260-L283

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

theorem Formalism.L2.Col.til_tmv_redA_iA (P : Pl E) {a : E} (h : IntAt P a) : redA P (iA F E a) = redP P a := by sorry
