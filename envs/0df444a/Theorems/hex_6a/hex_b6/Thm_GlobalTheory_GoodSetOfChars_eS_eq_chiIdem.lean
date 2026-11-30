-- Prove2me | Theorems.hex_6a.hex_b6.Thm_GlobalTheory_GoodSetOfChars_eS_eq_chiIdem
-- name    : GlobalTheory.GoodSetOfChars.eS_eq_chiIdem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:51:38.297492+00:00
-- url     : https://prove2.me/theorems/6ab67659-9c6c-5648-a0ce-f2ef28f7c26b
-- title:
--   Good Set Of Chars: e S eq chi Idem
-- statement:
--   The Good Set Of Chars construction uses the e S eq chi Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGoodSet.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGoodSet.lean#L14-L18

import Mathlib
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_5b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepRealisingCharOfMultiplicityOneStatement
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_fa.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodSetOfChars
open GlobalTheory.FinGL Formalism.L2.DIV Module

theorem GlobalTheory.GoodSetOfChars.eS_eq_chiIdem {K : Type} [Field K] {G : Type} [Group G] [Fintype G] (T : Formalism.MainNotions.PrimeDegreeVariant.GoodSet K G) (s : T.S) :
    Formalism.MainNotions.PrimeDegreeVariant.eS T s = chiIdem fun g => LinearMap.trace K (T.W s) (T.tau s g) := by sorry
