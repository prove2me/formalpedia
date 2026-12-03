-- Prove2me | Theorems.hex_c5.hex_f1.Thm_Formalism_L2_Col_absNorm_natCast
-- name    : Formalism.L2.Col.absNorm_natCast
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:35:39.035963+00:00
-- url     : https://prove2.me/theorems/c5f19fc2-7544-58c0-bd3a-b790fb1f36a9
-- title:
--   Col: abs Norm nat Cast
-- statement:
--   The Col construction uses the abs Norm nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L170-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L170-L175

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable (X : Fields)

theorem Formalism.L2.Col.absNorm_natCast (hrank : Module.finrank ℚ X.E = 2) (p : ℕ) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 X.E)}) = p ^ 2 := by sorry
