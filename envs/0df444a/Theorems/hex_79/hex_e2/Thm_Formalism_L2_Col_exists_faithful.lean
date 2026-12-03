-- Prove2me | Theorems.hex_79.hex_e2.Thm_Formalism_L2_Col_exists_faithful
-- name    : Formalism.L2.Col.exists_faithful
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:36:01.461157+00:00
-- url     : https://prove2.me/theorems/79e2475a-e5ce-505c-b5a7-39545e4cf965
-- title:
--   Col: exists faithful
-- statement:
--   The Col construction uses the exists faithful property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L365-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L365-L375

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

theorem Formalism.L2.Col.exists_faithful (G M : Type) [CommGroup G] [Finite G] [IsCyclic G] [Field M]
    [HasEnoughRootsOfUnity M (Monoid.exponent G)] : ∃ om : G →* Mˣ, Function.Injective om := by sorry
