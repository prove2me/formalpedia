-- Prove2me | Theorems.hex_d3.hex_8e.Thm_P2M_GlobalTheory_LeviCut_castAdd_ne_natAdd__c39b4d9d5da1
-- name    : P2M_GlobalTheory_LeviCut_castAdd_ne_natAdd__c39b4d9d5da1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:50:15.508385+00:00
-- url     : https://prove2.me/theorems/d38efdcf-895b-59c3-9957-81920ca1d187
-- title:
--   P2 M Global Theory Levi Cut cast Add ne nat Add  c39b4d9d5da1: P2 M Global Theory Levi Cut cast Add ne nat Add  c39b4d9d5da1
-- statement:
--   The P2 M Global Theory Levi Cut cast Add ne nat Add  c39b4d9d5da1 construction uses the P2 M Global Theory Levi Cut cast Add ne nat Add  c39b4d9d5da1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylRestrictionRowOperators.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylRestrictionRowOperators.lean#L46-L47

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Definitions.hex_0d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionRowOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut

theorem P2M_GlobalTheory_LeviCut_castAdd_ne_natAdd__c39b4d9d5da1 {p q : ℕ} (a : Fin p) (d : Fin q) : Fin.castAdd q a ≠ Fin.natAdd p d := by sorry

alias «GlobalTheory».«LeviCut».«castAdd_ne_natAdd'» := P2M_GlobalTheory_LeviCut_castAdd_ne_natAdd__c39b4d9d5da1
