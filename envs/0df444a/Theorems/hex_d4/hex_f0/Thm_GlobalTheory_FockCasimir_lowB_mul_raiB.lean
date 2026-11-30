-- Prove2me | Theorems.hex_d4.hex_f0.Thm_GlobalTheory_FockCasimir_lowB_mul_raiB
-- name    : GlobalTheory.FockCasimir.lowB_mul_raiB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:46:34.567052+00:00
-- url     : https://prove2.me/theorems/d4f025ee-dc9e-4b46-9a6a-6060437c4655
-- title:
--   Fock Casimir: low B mul rai B
-- statement:
--   The Fock Casimir construction uses the low B mul rai B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirFockAct1SubCasimirFockAct2.lean#L69-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirFockAct1SubCasimirFockAct2.lean#L69-L77

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_1c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirFockAct1SubCasimirFockAct2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockCasimir
variable {p q r s : ℕ}

theorem GlobalTheory.FockCasimir.lowB_mul_raiB (l m : Ln p q r s) :
    lowB l * raiB m = raiB m * lowB l + if l = m then 1 else 0 := by sorry
