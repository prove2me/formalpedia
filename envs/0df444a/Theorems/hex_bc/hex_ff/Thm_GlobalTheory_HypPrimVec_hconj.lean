-- Prove2me | Theorems.hex_bc.hex_ff.Thm_GlobalTheory_HypPrimVec_hconj
-- name    : GlobalTheory.HypPrimVec.hconj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:39:40.033191+00:00
-- url     : https://prove2.me/theorems/bcff62e9-b912-46f7-a8ee-99d5d4e824a3
-- title:
--   Hyp Prim Vec: hconj
-- statement:
--   The Hyp Prim Vec construction uses the hconj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsPrimitiveVectorNormNegHyperbolicPair.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsPrimitiveVectorNormNegHyperbolicPair.lean#L12-L13

import Mathlib
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_09.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIdealCoprimeConjMulEqSpanSingletonStatement
import Definitions.hex_7e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPrimitiveVectorNormNegHyperbolicPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions
open GlobalTheory GlobalTheory.HypPrimVec
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem GlobalTheory.HypPrimVec.hconj (x y : S.V) : star (S.hT x y) = S.hT y x := by sorry
