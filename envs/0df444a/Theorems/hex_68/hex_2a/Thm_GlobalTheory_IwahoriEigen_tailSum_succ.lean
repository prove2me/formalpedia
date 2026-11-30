-- Prove2me | Theorems.hex_68.hex_2a.Thm_GlobalTheory_IwahoriEigen_tailSum_succ
-- name    : GlobalTheory.IwahoriEigen.tailSum_succ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:05:03.630819+00:00
-- url     : https://prove2.me/theorems/682a6348-7321-573a-83c0-e04400df3478
-- title:
--   Iwahori Eigen: tail Sum succ
-- statement:
--   The Iwahori Eigen construction uses the tail Sum succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvaluesOfNewton.lean#L136-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvaluesOfNewton.lean#L136-L144

import Mathlib
import Definitions.hex_3b.hex_fd.Def_Formalism_JacquetSubsetSums_JacquetSubsetSum
import Definitions.hex_67.hex_6d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IwahoriSubgroup
import Definitions.hex_44.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_PremisesModel
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IwahoriEigenvaluesOfNewton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.IwahoriEigen

theorem GlobalTheory.IwahoriEigen.tailSum_succ {r : ℕ} (b : Fin r → ℕ) (j : Fin r) :
    tailSum b j = tailSum b (j + 1) + b j := by sorry
