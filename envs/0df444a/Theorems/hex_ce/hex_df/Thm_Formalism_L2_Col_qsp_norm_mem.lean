-- Prove2me | Theorems.hex_ce.hex_df.Thm_Formalism_L2_Col_qsp_norm_mem
-- name    : Formalism.L2.Col.qsp_norm_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:37:59.796416+00:00
-- url     : https://prove2.me/theorems/cedffb7f-d031-5ebc-ab03-8e24ff9e9e77
-- title:
--   Col: qsp norm mem
-- statement:
--   The Col construction uses the qsp norm mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQSplit.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQSplit.lean#L23-L34

import Definitions.hex_73.hex_08.Def_Formalism_LocalToGlobal_Columns_TiedGlSplit
import Definitions.hex_e6.hex_f8.Def_Formalism_LocalToGlobal_Columns_TwQDefs
import Definitions.hex_67.hex_90.Def_Formalism_LocalToGlobal_Columns_TwQSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.L2.DIV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : Formalism.BasicNotions.CMData F E)
include hc

theorem Formalism.L2.Col.qsp_norm_mem (a : 𝓞 E) : ∃ b : 𝓞 F, algebraMap (𝓞 F) (𝓞 E) b = a * cO E a := by sorry
