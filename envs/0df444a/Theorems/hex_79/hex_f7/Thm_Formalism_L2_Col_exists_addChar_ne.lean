-- Prove2me | Theorems.hex_79.hex_f7.Thm_Formalism_L2_Col_exists_addChar_ne
-- name    : Formalism.L2.Col.exists_addChar_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:35:55.060178+00:00
-- url     : https://prove2.me/theorems/79f71118-fd15-57ab-a155-cc05ee3ab55e
-- title:
--   Col: exists add Char ne
-- statement:
--   The Col construction uses the exists add Char ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L354-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L354-L363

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

theorem Formalism.L2.Col.exists_addChar_ne {A M : Type} [CommRing A] [Finite A] [Nontrivial A] [Field M]
    [HasEnoughRootsOfUnity M (Monoid.exponent (Multiplicative A))] : ∃ ψ : AddChar A M, ψ ≠ 1 := by sorry
