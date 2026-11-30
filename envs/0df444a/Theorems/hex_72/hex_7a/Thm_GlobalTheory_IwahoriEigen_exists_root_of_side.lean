-- Prove2me | Theorems.hex_72.hex_7a.Thm_GlobalTheory_IwahoriEigen_exists_root_of_side
-- name    : GlobalTheory.IwahoriEigen.exists_root_of_side
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:05:10.900897+00:00
-- url     : https://prove2.me/theorems/727ae612-7582-5673-96e1-9ec5c88c1475
-- title:
--   Iwahori Eigen: exists root of side
-- statement:
--   The Iwahori Eigen construction uses the exists root of side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvaluesOfNewton.lean#L83-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvaluesOfNewton.lean#L83-L131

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

theorem GlobalTheory.IwahoriEigen.exists_root_of_side {O : Type*} [CommRing O] [IsLocalRing O] (ϖ : O)
    (hϖ : ϖ ∈ IsLocalRing.maximalIdeal O) [IsAdicComplete (Ideal.span {ϖ}) O]
    (P : O[X]) (i b e : ℕ) (u w : Oˣ)
    (h0 : P.coeff i * (ϖ ^ b) ^ i = u * ϖ ^ e)
    (h1 : P.coeff (i + 1) * (ϖ ^ b) ^ (i + 1) = w * ϖ ^ e)
    (h2 : ∀ j, j ≠ i → j ≠ i + 1 → ϖ ^ (e + 1) ∣ P.coeff j * (ϖ ^ b) ^ j) :
    ∃ y : O, IsUnit y ∧ P.IsRoot (ϖ ^ b * y) := by sorry
