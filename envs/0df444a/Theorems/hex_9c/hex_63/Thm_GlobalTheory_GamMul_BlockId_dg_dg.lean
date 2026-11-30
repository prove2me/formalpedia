-- Prove2me | Theorems.hex_9c.hex_63.Thm_GlobalTheory_GamMul_BlockId_dg_dg
-- name    : GlobalTheory.GamMul.BlockId.dg_dg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:34:17.68316+00:00
-- url     : https://prove2.me/theorems/9c6328cc-4b85-573d-9558-913b7e24522d
-- title:
--   Block Id: dg dg
-- statement:
--   The Block Id construction uses the dg dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicBlockDecompositionEmbed.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicBlockDecompositionEmbed.lean#L13-L28

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutLinPack
import Definitions.hex_7a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdSumSymmLt
import Definitions.hex_61.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixValuesUnipotentDiagonalStatement
import Definitions.hex_94.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentDetOneAndTrivialStatement
import Definitions.hex_73.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockConjUnipotentStatement
import Definitions.hex_1f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicBlockDecompositionEmbed
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.BlockId

theorem GlobalTheory.GamMul.BlockId.dg_dg {R : Type} [CommRing R] (n m o p : ℕ) (hm : m ≤ n) (hp : o + p ≤ m) (g : GL (Fin p) R) :
    dg n 0 (dg m o g) = dg n o g := by sorry
