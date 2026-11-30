-- Prove2me | Theorems.hex_6f.hex_23.Thm_GlobalTheory_IwahoriEigen_isUnit_iff
-- name    : GlobalTheory.IwahoriEigen.isUnit_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T07:04:54.964662+00:00
-- url     : https://prove2.me/theorems/6f231cc5-03b3-5a98-9b36-b3469b7d0a9c
-- title:
--   Iwahori Eigen: is Unit iff
-- statement:
--   The Iwahori Eigen construction uses the is Unit iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvaluesOfNewton.lean#L274-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IwahoriEigenvaluesOfNewton.lean#L274-L275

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
open GlobalTheory.IndefiniteRowSideFullHecke.IwahoriSubgroup Filter Topology WithZero
variable {F : Type} [Field F] [Valued F ℤᵐ⁰]

theorem GlobalTheory.IwahoriEigen.isUnit_iff (x : Int F) : IsUnit x ↔ Valued.v (x : F) = 1 := by sorry
