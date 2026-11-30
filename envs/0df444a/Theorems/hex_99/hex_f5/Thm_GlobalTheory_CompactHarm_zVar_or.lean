-- Prove2me | Theorems.hex_99.hex_f5.Thm_GlobalTheory_CompactHarm_zVar_or
-- name    : GlobalTheory.CompactHarm.zVar_or
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:49:40.22318+00:00
-- url     : https://prove2.me/theorems/99f5dabd-f57d-5a75-bd98-00a6ead25c31
-- title:
--   Compact Harm: z Var or
-- statement:
--   The Compact Harm construction uses the z Var or property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L203-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L203-L208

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

theorem GlobalTheory.CompactHarm.zVar_or (s : Ix m 0 × Ix k l) : (∃ u, zVar m k l u = s) ∨ ∃ w, yVar' m k l w = s := by sorry
