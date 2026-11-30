-- Prove2me | Theorems.hex_a0.hex_ab.Thm_GlobalTheory_FockEmbExp_continuous_emb
-- name    : GlobalTheory.FockEmbExp.continuous_emb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T09:40:30.053611+00:00
-- url     : https://prove2.me/theorems/a0ab52ef-7d33-4567-80ac-f1ab11ff4401
-- title:
--   Fock Emb Exp: continuous emb
-- statement:
--   The Fock Emb Exp construction uses the continuous emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockDerivedActionsTensorMembers.lean#L115-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockDerivedActionsTensorMembers.lean#L115-L136

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_52.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockEmbExp
open Formalism.BasicNotions.TH Matrix
open scoped Kronecker
variable {p q r s : ℕ}
variable {T0 : GrpData (p * r + q * s) (p * s + q * r)} {T1 : GrpData p q} {T2 : GrpData r s}

theorem GlobalTheory.FockEmbExp.continuous_emb (F : FockData T0 T1 T2) : Continuous F.emb := by sorry
