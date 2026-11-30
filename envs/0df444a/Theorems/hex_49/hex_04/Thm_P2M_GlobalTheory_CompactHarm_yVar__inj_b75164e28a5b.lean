-- Prove2me | Theorems.hex_49.hex_04.Thm_P2M_GlobalTheory_CompactHarm_yVar__inj_b75164e28a5b
-- name    : P2M_GlobalTheory_CompactHarm_yVar__inj_b75164e28a5b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:50.681292+00:00
-- url     : https://prove2.me/theorems/4904f6c7-5ced-5066-8908-f853fc3fe604
-- title:
--   P2 M Global Theory Compact Harm y Var  inj b75164e28a5b: P2 M Global Theory Compact Harm y Var  inj b75164e28a5b
-- statement:
--   The P2 M Global Theory Compact Harm y Var  inj b75164e28a5b construction uses the P2 M Global Theory Compact Harm y Var  inj b75164e28a5b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L198-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L198-L199

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLineMatrixKroneckerRightFactor
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm
open GlobalTheory GlobalTheory.CompactHarm
variable {m k l : ℕ}

theorem P2M_GlobalTheory_CompactHarm_yVar__inj_b75164e28a5b : Function.Injective (yVar' m k l) := by sorry

alias «GlobalTheory».«CompactHarm».«yVar'_inj» := P2M_GlobalTheory_CompactHarm_yVar__inj_b75164e28a5b
