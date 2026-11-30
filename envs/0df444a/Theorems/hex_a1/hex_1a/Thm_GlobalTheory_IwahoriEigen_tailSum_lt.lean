-- Prove2me | Theorems.hex_a1.hex_1a.Thm_GlobalTheory_IwahoriEigen_tailSum_lt
-- name    : GlobalTheory.IwahoriEigen.tailSum_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:05:32.641017+00:00
-- url     : https://prove2.me/theorems/a11af304-5e8c-5617-be09-9b7e144ec649
-- title:
--   Iwahori Eigen: tail Sum lt
-- statement:
--   The Iwahori Eigen construction uses the tail Sum lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvaluesOfNewton.lean#L146-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvaluesOfNewton.lean#L146-L180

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

theorem GlobalTheory.IwahoriEigen.tailSum_lt {r : ℕ} {b : Fin r → ℕ} (hb : StrictAnti b) (i : Fin r) (j : ℕ) (hj : j ≤ r)
    (h0 : j ≠ i) (h1 : j ≠ i + 1) :
    tailSum b i + b i * i + 1 ≤ tailSum b j + b i * j := by sorry
