-- Prove2me | Theorems.hex_69.hex_9a.Thm_GlobalTheory_IwahoriEigen_exists_root_of_coeff
-- name    : GlobalTheory.IwahoriEigen.exists_root_of_coeff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:05:18.147659+00:00
-- url     : https://prove2.me/theorems/699aabca-cc33-49ae-8b8b-19fd672c497c
-- title:
--   Iwahori Eigen: exists root of coeff
-- statement:
--   The Iwahori Eigen construction uses the exists root of coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvaluesOfNewton.lean#L182-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvaluesOfNewton.lean#L182-L198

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

theorem GlobalTheory.IwahoriEigen.exists_root_of_coeff {O : Type*} [CommRing O] [IsLocalRing O] (ϖ : O)
    (hϖ : ϖ ∈ IsLocalRing.maximalIdeal O) [IsAdicComplete (Ideal.span {ϖ}) O]
    {r : ℕ} {b : Fin r → ℕ} (hb : StrictAnti b) (P : O[X]) (hP : P.natDegree ≤ r)
    (h : ∀ j ≤ r, ∃ u : Oˣ, P.coeff j = u * ϖ ^ tailSum b j) (i : Fin r) :
    ∃ y : O, IsUnit y ∧ P.IsRoot (ϖ ^ b i * y) := by sorry
