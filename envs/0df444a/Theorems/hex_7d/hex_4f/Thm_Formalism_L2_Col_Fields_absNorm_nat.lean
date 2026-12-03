-- Prove2me | Theorems.hex_7d.hex_4f.Thm_Formalism_L2_Col_Fields_absNorm_nat
-- name    : Formalism.L2.Col.Fields.absNorm_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:31:03.896142+00:00
-- url     : https://prove2.me/theorems/7d4f5e03-f596-545e-b2c2-f684311bccf7
-- title:
--   Fields: abs Norm nat
-- statement:
--   The Fields construction uses the abs Norm nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L621-L625
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L621-L625

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.Fields
variable (X : Fields)

theorem Formalism.L2.Col.Fields.absNorm_nat (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 X.E)}) = n ^ Module.finrank ℚ X.E := by sorry
