-- Prove2me | Theorems.hex_89.hex_66.Thm_GlobalTheory_MinorNorm_addCol_exp
-- name    : GlobalTheory.MinorNorm.addCol_exp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T22:28:21.921931+00:00
-- url     : https://prove2.me/theorems/89669bc4-f145-4fb7-ab25-2660c533b8f7
-- title:
--   Minor Norm: add Col exp
-- statement:
--   The Minor Norm construction uses the add Col exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolarisationOperatorApplyVariable.lean#L584-L590
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolarisationOperatorApplyVariable.lean#L584-L590

import Mathlib
import Definitions.hex_ae.hex_14.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BottomMinor
import Definitions.hex_1f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolarisationOperatorApplyVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.MinorNorm
open GlobalTheory.IndefiniteRowSideFullHecke.CornerMinors
variable {l : ℕ}

theorem GlobalTheory.MinorNorm.addCol_exp {a : Fin l → ℕ} (ha : Antitone a) (K i : Fin l) :
    addCol a K i - nextPart (addCol a K) i = (a i - nextPart a i) + if i = K then 1 else 0 := by sorry
